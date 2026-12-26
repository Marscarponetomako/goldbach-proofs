"""Check from source with no cached local imports. Use Lean 4.36 and the
Mathlib commit in the README: lake env python /absolute/path/to/verify.py
The optional --lean argument selects a specific Lean executable."""
import os,sys,subprocess,tempfile,time,re,shutil,argparse
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
os.environ['LEAN_NUM_THREADS']='1'
opts=['-t1','-DElab.async=false','-s65536','-DwarningAsError=true']
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--temp',type=Path)
    args=ap.parse_args()
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    print(version,flush=True)
    if 'version 4.36.0' not in version:raise SystemExit('Expected Lean 4.36.0')
    builds=[str(Path(p).resolve())for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    rootfiles={x.stem:x for x in root.glob('*.lean')}
    order={}
    def visit(n):
        if n in order:return
        data=rootfiles[n].read_bytes()
        for v in re.findall(r'^import (\S+)',data.decode(),re.M):
            if v in rootfiles:visit(v)
            elif not v.startswith('Mathlib.'):raise ValueError(v)
        order[n]=sha256(data).hexdigest()
    visit('BoundsFive')
    if set(rootfiles)!=set(order):raise ValueError('unreferenced Lean sources')
    flags=0 if sys.platform!='win32' else subprocess.BELOW_NORMAL_PRIORITY_CLASS|subprocess.CREATE_NO_WINDOW
    with tempfile.TemporaryDirectory(prefix='lean4-five-',dir=args.temp) as cache:
        cache=Path(cache).resolve()
        os.environ['LEAN_PATH']=os.pathsep.join([str(cache),*builds])
        for j,(mod,sha) in enumerate(order.items(),1):
            mem='-M6550' if mod=='Bounds' else '-M3400'
            print(f'[{j}/{len(order)}] {mod}.lean sha256 {sha}',flush=True)
            t=time.monotonic()
            p=subprocess.run([args.lean,*opts,mem,'-o',str(cache/(mod+'.olean')),mod+'.lean'],
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,creationflags=flags,cwd=root)
            out=p.stdout.decode('utf-8',errors='replace')
            print(out,end='',flush=True)
            if p.returncode or re.search(r'sorryAx|warning:|error:|native_decide',out):
                raise SystemExit(p.returncode or 1)
            for ax in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out):
                if set(x.strip() for x in ax.split(','))-{'Classical.choice','propext','Quot.sound'}:
                    raise ValueError(ax)
            if mod=='BoundsFive' and "'StateRange.boundsFive' depends on axioms:" not in out:
                raise ValueError('missing summary')
            print('OK',mod,round(time.monotonic()-t,2),flush=True)
    print('PASS StateRange.boundsFive',flush=True)
if __name__=='__main__':main()
