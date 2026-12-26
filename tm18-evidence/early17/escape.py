"""Finite non-halting certificates for trajectories which must eventually halt.
All configurations are exact Python big integers. A drift certificate compares
the whole active half, plus the extreme of the intervening head coordinates."""
from second import *
from rerun import compact
def mustStop(p,q):
    n=p+q
    return not any(pr(a) and pr(n-a) for a in range(2,p+1))
def stream(t,p,q,cap=512):
    s,l,r=C(p,q);x=0
    for i in range(cap+1):
        yield x,s,l,r
        v=t[2*s+(r&1)]
        if v is None:break
        s,d,w=v
        if d:l,r=2*l+w,r>>1;x+=1
        else:l,r=l//2,r//2*4+2*w+l%2;x-=1
def witness(t,p,q,cap=512):
    assert mustStop(p,q)
    left=[];right=[]
    for j,(x,s,l,r) in enumerate(stream(t,p,q,cap)):
        while left and left[-1][0]<x:left.pop()
        while right and right[-1][0]>x:right.pop()
        for stack,a,sign in [(left,2*l+(r&1),-1),(right,r,1)]:
            for y,u,v,i in reversed(stack):
                if s==u and a==v:
                    return p,q,i,j,sign
            stack.append((x,s,a,j))
def checkEscape(t,v):
    p,q,i,j,sign=v
    assert p>=1 and q>=2 and mustStop(p,q) and 0<=i<j
    hist=list(stream(t,p,q,j))
    assert len(hist)==j+1
    x,s,l,r=hist[i];y,z,a,b=hist[j]
    assert s==z and sign in (-1,1)
    assert all((pt[0]-x)*sign>=0 for pt in hist[i:])
    if sign==1:assert r==b
    else:assert l==a and r%2==b%2
    return True
def escape(t,cap=512):
    for p,q in [(1,2),(2,4),(4,7),(9,2),(1,3),(2,9),(1,6),(2,8),(3,8),(6,5),(3,3+8),(4,13)]:
        if mustStop(p,q):
            w=witness(t,p,q,cap)
            if w:
                assert checkEscape(t,w)
                return w
if __name__=='__main__':
    from sys import argv
    f=Path(argv[1] if len(argv)>1 else 'dropFAR3.remain')
    counts=Counter()
    for i,s in enumerate(f.read_text().splitlines()):
        t=decode(compact(s))
        w=escape(t)
        if w:counts[w[:2]]+=1
        else:print(i,'open')
    print(counts)
