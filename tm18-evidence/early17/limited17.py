"""Replay each residual 18-state table as one of:
  exact terminal, escape, collision, short backward tree, regular invariant.
Outputs an explicit ledger and verifies all finite witnesses deterministically."""
from pathlib import Path
from check_far import cert
from escape import *
from escape_fast import escape
from reverse import reverseTest
from collide import matchRuns
import subprocess,sys,json
def far_pass(source,lo,hi,nt,cmd):
    if not source:return {}
    exe=cmd+('.exe' if sys.platform=='win32' else '')
    run=subprocess.run([str(Path(exe).resolve()),str(lo),str(hi),str(nt),'0','18'],input='\n'.join(source)+'\n',capture_output=True,check=True,text=True)
    lines=run.stdout.splitlines()
    assert len(lines)==len(source)
    result={}
    for j,row in enumerate(lines):
        i,s,label,*rest=row.split()
        assert int(i)==j and s==source[j]
        if label=='open':continue
        assert label=='W'
        p,q,m,d,data=rest
        assert int(d)*2==len(data)
        result[s]=['dfa',int(p),int(q),int(m),data]
    return result

def readLog(path):
    tabs=[]
    total=openCount=0
    for line in Path(path).read_text('ascii').splitlines():
        if line.startswith('open '):
            s=line[5:]
            assert len(s)==108 and s[6:9]=='---'
            tabs.append(s)
        elif line.startswith('Case'):
            a=line.split()
            openCount+=int(a[a.index('left')+1])
            j=a.index('total') if 'total' in a else a.index('covered')
            total+=int(a[j+1])
    assert len(tabs)==openCount
    print('Covered',total,'residual',len(tabs),'unique',len(set(tabs)),flush=True)
    return sorted(set(tabs))
def verify(source,proofs):
    assert set(source)==set(proofs)
    for s,v in proofs.items():
        t=decode(compact(s))
        if v[0]=='dfa':
            _,p,q,m,ds=v
            assert (p,q)==(0,0) or p>=1 and q>=2
            assert m in (0,1) and len(ds)%2==0
            assert cert(t,p,q,m,[tuple(map(int,ds[i:i+2]))for i in range(0,len(ds),2)])
        elif v[0]=='escape':assert checkEscape(t,v[1:])
        elif v[0]=='exact':assert tuple(v[1:])==matchRuns(t,12,550)
        elif v[0]=='cross':assert tuple(v[1:])==matchRuns(t,18,550)
        elif v[0]=='rev':assert tuple(v[1:])==reverseTest(t,500,14)
        else:raise AssertionError(v)
def main(path):
    out=Path(path).with_suffix('.proofs')
    source=readLog(path)
    if out.exists():proofs=json.loads(out.read_text())
    else:
        proofs=far_pass(source,1,2,10,'far')
        print('FAR 1-2:',len(proofs),flush=True)
        for s in source:
            if s in proofs:continue
            t=decode(compact(s))
            a=escape(t,720)
            if a:proofs[s]=['escape',*a];continue
            a=matchRuns(t,12,550)
            if a:proofs[s]=['exact',*a];continue
            a=reverseTest(t,500,14)
            if a:proofs[s]=['rev',*a]
        remain=[s for s in source if s not in proofs]
        print('before FAR 3-4:',len(remain),flush=True)
        proofs.update(far_pass(remain,3,4,12,'far128'))
        remain=[s for s in source if s not in proofs]
        if remain:
            for s in remain:
                a=matchRuns(decode(compact(s)),18,550)
                if a:proofs[s]=['cross',*a]
            remain=[s for s in source if s not in proofs]
            print('pending before slow scans',len(remain),flush=True)
            remain=[s for s in source if s not in proofs]
        if remain:
            print('inconclusive:',len(remain))
            Path(path).with_suffix('.incomplete').write_text(json.dumps(proofs))
            Path(path).with_suffix('.unknown').write_text('\n'.join(remain))
            return
        out.write_text(json.dumps(proofs,separators=(',',':'),sort_keys=True))
    verify(source,proofs)
    print('Verified',Counter(a[0] for a in proofs.values()),flush=True)
if __name__=='__main__':main(sys.argv[1])
