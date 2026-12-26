"""Independent final verifier of short contact certificates.
D uses the proved NoRay theorem, including non-halting legal orbits.
C uses only positive reachability, uniqueness of halt, and the arithmetic update.
No arbitrary run length or partial failure is evidence of nonexistence."""
from pathlib import Path
from escape import stream,decode,compact
from collide import fingerprint,feasibleStop
from check_far import cert
from reverse import rev
from second import C,target
from collections import Counter
import subprocess,time,sys
def state(t,p,q,i,history=False):
    assert 1<=p and 2<=q and 0<=i
    a=list(stream(t,p,q,i))
    assert len(a)==i+1
    return a if history else a[-1][1:]
def verify(tab,s):
    assert len(tab)==108 and tab[6:9]=='---' and tab.count('---')==1
    t=decode(compact(tab));assert len(t)==18*2
    kind,*v=s.split()
    if kind=='Z':
        import ladder
        assert len(v)==4 and ladder.check(t,*map(int,v[:3]),v[3])
        return
    if kind=='V':
        import param
        assert len(v)==7 and param.check(t,*map(int,v[:6]),v[6])
        return
    if kind in ('W','T','Y'):
        from cycles import check
        assert check(t,kind,*map(int,v))
        return
    if kind=='N':
        from nword import close
        p,q,w,m,z,d,n=map(int,v)
        assert (p==0 and q==0 or p>=1 and q>=2) and n>0
        assert close(t,p,q,w,m,z,d,n)==n
        return
    if kind=='B':
        from linger import checkBoot
        assert checkBoot(t,s)
        return
    if kind=='F':
        p,q,m=map(int,v[:3]);D=v[3]
        assert (p==0 and q==0 or p>=1 and q>=2) and m in (0,1) and len(D)%2==0
        assert cert(t,p,q,m,[tuple(map(int,D[i:i+2]))for i in range(0,len(D),2)])
        return
    if kind=='R':
        p,q,n=map(int,v)
        assert (p==0 and q==0 or p>=1 and q>=2) and n>0
        src={(i,0,0)for i in range(18)} if p==0 else {C(p,q)}
        assert rev(t,target(p,q),src,n)==n
        return
    if kind=='D':
        p,q,i,j,d=map(int,v)
        assert 0<=i<j and d in (0,1,-1)
        hist=state(t,p,q,j,True)
        x,a,l,r=hist[i];y,b,L,R=hist[j]
        assert a==b
        if d==0: assert (l,r)==(L,R)
        else:
            assert all(d*(h[0]-x)>=0 for h in hist[i:])
            if d==1:assert r==R
            else:assert l==L and r%2==R%2
        return
    if kind=='C':
        p,q,i,r,b,j=map(int,v)
        assert state(t,p,q,i)==state(t,r,b,j)
        a=fingerprint(p,q,38);c=fingerprint(r,b,38)
        assert a!=c and max(a,c)>0
        return
    if kind=='H':
        p,q,i=map(int,v)
        z,l,r=state(t,p,q,i)
        assert t[2*z+r%2] is None
        assert not feasibleStop(fingerprint(p,q,38),z,l,r,38)
        return
    raise ValueError(s)
def runexe(exe,args,tabs):
    if not tabs:return []
    exe=Path(exe+('.exe' if sys.platform=='win32' else '')).resolve()
    flags=subprocess.BELOW_NORMAL_PRIORITY_CLASS|subprocess.CREATE_NO_WINDOW if sys.platform=='win32' else 0
    rows=subprocess.run([str(exe),*map(str,args)],capture_output=True,check=True,text=True,input='\n'.join(tabs)+'\n',creationflags=flags).stdout.splitlines()
    assert len(rows)==len(tabs)
    return rows
def fast(tabs,high=12,cap=600):
    return runexe('contacts',[high,cap],tabs)
def far(tabs,lo=1,hi=2,num=17,limit=0):
    rows=runexe('far128'if hi>2 else 'far',[lo,hi,num,limit,18],tabs)
    out=[]
    for j,row in enumerate(rows):
        i,tab,k,*v=row.split()
        assert int(i)==j and tab==tabs[j] and k in ('open','W')
        out.append('?' if k=='open' else ' '.join(['F',*v[:3],v[4]]))
    return out
def timed(tabs):
    clock=time.perf_counter()
    rows=fast(tabs)
    print('fast',len(tabs),Counter(x[0] for x in rows),round(time.perf_counter()-clock,2),flush=True)
    for t,w in zip(tabs,rows):
        if w!='?':verify(t,w)
    rem=[t for t,w in zip(tabs,rows)if w=='?']
    print('checked',round(time.perf_counter()-clock,2),flush=True)
    rows=far(rem)
    for t,w in zip(rem,rows):
        if w!='?':verify(t,w)
    print('far',Counter(x[0]for x in rows),round(time.perf_counter()-clock,2),flush=True)
if __name__=='__main__':
    import random
    for file in sys.argv[1:]:
        S=[x.strip()[5:] for x in open(file) if x.startswith('open ') and len(x.strip())==113]
        timed(random.Random(508).sample(S,min(3000,len(S))))
