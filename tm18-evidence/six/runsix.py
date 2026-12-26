"""Split the six-state exhaustive check over its first three decisions.
Each first decision has at most three destination states. Before the
second, at most three states have names and the least unassigned source
cannot be outside them. The third decision is split into all 24 choices.
Temporary files are only trusted after a successful process exit."""
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
from itertools import product
from random import Random
import subprocess,time,sys,hashlib,re
exe=Path('six'+('.exe' if sys.platform=='win32' else '')).resolve()
folder=Path('parts6')
def splits():
    return list(product(range(12),range(16),range(24)))
def file(j):return folder/('%02d-%02d-%02d.txt'%j)
def parse(p):
    s=p.read_text('ascii').splitlines()
    assert len(s)>=3 and s[-3].startswith("Visits ") and s[-2].startswith("ByTest ")
    h=s[-1].split()
    assert h[0]=="Full" and h[2]=="Unknown" and len(s)==int(h[3])+3
    assert int(h[1])==sum(map(int,s[-2].split()[1:])) and s[-2].split()[1]==h[3]
    assert all(len(row)==36 and row[6:9]=='---' for row in s[:-3])
    return int(h[1]),len(s)-3,float(h[-1])
def run(j):
    p=file(j)
    if not p.exists():
        flags=subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW if sys.platform=='win32' else 0
        stage=p.with_suffix('.tmp')
        with stage.open('wb') as out:
            subprocess.run([str(exe),'6','36',*map(str,j)],stdout=out,creationflags=flags,check=True)
        stat=parse(stage)
        stage.replace(p)
        return stat
    return parse(p)
def main(n,part=0,stride=1):
    folder.mkdir(exist_ok=True)
    jobs=splits();Random(20261226).shuffle(jobs)
    todo=jobs[part::stride]
    t=time.perf_counter()
    a=b=c=0
    with ThreadPoolExecutor(n) as pool:
        for i,f in enumerate(as_completed([pool.submit(run,j) for j in todo]),1):
            x,y,z=f.result()
            a+=x;b+=y;c+=z
            if i%100==0 or i==len(todo):
                line='%d/%d full=%d residual=%d cpu=%.1fs elapsed=%.1fs'%(i,len(todo),a,b,c,time.perf_counter()-t)
                print(line,flush=True)
                (folder/('progress%d.log'%part)).write_text(line+'\n','ascii')
if __name__=='__main__':main(*map(int,sys.argv[1:]))
