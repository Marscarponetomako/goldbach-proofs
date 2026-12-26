"""Exhaust every first unknown O0, with next-state symmetry P,Q,R.
No unexplored tail at a successful end. Check every summary and residual."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import Counter
import subprocess,sys,json,time
def indices(k):
    count=4*min(k,16)
    return [(w,a) for a in range(count-1,-1,-1)for w in (1,0)]
def parse(p):
    data=p.read_text('ascii').splitlines()
    assert len(data)>=5
    line=data[-1].split()
    assert line[0]=='Case' and line[-2:]==['interrupted','0']
    assert len(data)-5==int(line[7])
    assert all(x.startswith('open ') and len(x)==113 for x in data[:-5])
    assert sum(map(int,data[-2].split()[1:10]))+sum(map(int,data[-2].split()[11:]))+int(line[7])==int(line[5])
    return int(line[5]),int(line[7]),float(line[9])
def file(k,w,a):return Path('gates%d'%k)/('%d-%02d.log'%(w,a))
def runner(k,w,a):
    exe=Path('project'+('.exe' if sys.platform=='win32' else '')).resolve()
    p=file(k,w,a)
    if p.exists():return parse(p)
    flags=subprocess.BELOW_NORMAL_PRIORITY_CLASS|subprocess.CREATE_NO_WINDOW if sys.platform=='win32' else 0
    stage=p.with_suffix('.tmp')
    with stage.open('wb') as out:subprocess.run([str(exe),str(k),str(w),str(a)],stdout=out,creationflags=flags,check=True)
    stat=parse(stage)
    stage.replace(p)
    return stat
def run(k,n):
    path=file(k,0,0).parent
    path.mkdir(exist_ok=True); t=time.perf_counter()
    vals=[0]*3
    with ThreadPoolExecutor(n) as pool:
        for i,f in enumerate(as_completed([pool.submit(runner,k,*j)for j in indices(k)]),1):
            vals=[x+y for x,y in zip(vals,f.result())]
            line=('%d/%d full=%d residual=%d sec=%.2f elapsed=%.1f'%(i,len(indices(k)),*vals,time.perf_counter()-t))
            (path/'progress.txt').write_text(line+'\n')
            if i%8==0:print(line,flush=True)
    target=Path('ports%d.log'%k)
    with target.open('w') as f:
        for w,a in indices(k):f.write(file(k,w,a).read_text('ascii'))
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))