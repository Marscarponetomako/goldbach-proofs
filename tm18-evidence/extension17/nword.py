"""Forward invariant refined by the clipped count of 1s outside the window.
No machine simulation time limit is used to reject. The finite simulation
prefix is checked exactly both for hits and for its terminal configuration.
If the overapproximation closes and omits the requested endpoint, reject."""
from contact_check import *
from functools import lru_cache
from itertools import product
from collections import deque
def reduce_tail(x,z,mode):
    if mode==0:return min(z,x.bit_count())
    if mode==1:return x.bit_count()%(z+1)
    if mode==2:return min(z,x.bit_length())
    if mode==3:return 0 if x==0 else 1+(x.bit_length()-1)%z
    if mode==4:return 0 if x==0 else 1+(x.bit_count()-1)%z
    raise ValueError()
def more(t,b,z,mode):
    if mode==0:return min(z,t+b)
    if mode==1:return (t+b)%(z+1)
    if mode==2:return min(z,t+1) if t else b
    if mode==3:return 1+t%z if t else b
    if mode==4:return 1+(t-1+b)%z if t else b
    raise ValueError()
@lru_cache(maxsize=10)
def alphabet(m,z,mode):
    mask=(1<<m)-1
    codes=range((z+1)<<m)
    def push(x,b):
        tail=more(x>>m,(x>>(m-1))&1,z,mode)
        return (tail<<m)|((2*x+b)&mask)
    table=[(push(x,0),push(x,1)) for x in codes]
    inv=[[]for x in codes]
    for i,v in enumerate(table):
        for j in v:inv[j].append(i)
    return table,inv
def close(t,p,q,warm,m,z,mode,cap=30000):
    assert 0<=warm<10000000 and 1<=m<=18 and 0<=z<64 and (mode<3 or z)
    dst=target(p,q)
    if p:
        start=None
        for j,(_,s,l,r) in enumerate(stream(t,p,q,warm)):
            if (s,l,r)==dst:return 0
            if j==warm:start=[(s,l,r)]
        if start is None:return 0
    else:
        assert warm==0
        start=[(s,0,0) for s in range(len(t)//2)]
    def proj(z1):
        return (z1&((1<<m)-1))|(reduce_tail(z1>>m,z,mode)<<m)
    def label(x):
        s,l,r=x;return s,proj(l),r&1,proj(r>>1)
    goal=label(dst)
    side=[{0},{0}]
    for s,l,r in start:
        for d,a in enumerate((l>>1,r>>2)):
            while a:
                side[d].add(proj(a));a>>=1
    if (z+1)<<m <= 16384:
        push,pop=alphabet(m,z,mode)
        def apply(x,w):return push[x][w]
        def extend(y):return pop[y]
    else:
        lowmask=(1<<m)-1
        def apply(x,w):
            head=x&lowmask
            return ((more(x>>m,head>>(m-1),z,mode)<<m) |
                     ((2*head+w)&lowmask))
        @lru_cache(maxsize=50000)
        def extend(y):
            a=(y&lowmask)>>1
            return [v for h in range(2*(z+1)) if
                    apply(v:=a+(h<<(m-1)),y&1)==y]
    seen=set(label(w) for w in start)
    queue=list(seen)
    if goal in seen:return 0
    # Revisit all windows whenever a new far-tail letter appears.
    while True:
        upd=False
        for s,l,b,r in queue:
            v=t[2*s+b]
            if v is None:continue
            j,d,w=v
            x,y=(l,r) if d else (r,l)
            if x not in side[1-d]:side[1-d].add(x);upd=True
            ret=apply(x,w)
            for a in extend(y):
                if a not in side[d]:continue
                nxt=(j,ret,y&1,a) if d else (j,a,y&1,ret)
                if nxt==goal:return 0
                if nxt not in seen:
                    seen.add(nxt);queue.append(nxt)
                    if len(queue)>cap:return 0
        if not upd:return len(queue)
def probe(t):
    for p,q in [(1,2),(2,2),(0,0),(2,4),(3,3)]:
        for w in ([0,580] if p else [0]):
            for m,z,mode in [(4,1,0),(5,3,0),(7,0,0),(7,1,0),(9,1,0)]:
                n=close(t,p,q,w,m,z,mode,24000)
                if n:return (p,q,w,m,z,mode,n)
if __name__=='__main__':
    from baycheck import getpaths
    t0=time.monotonic()
    for j in [0,1,2,3,4]:
        for s in getpaths(j)[2].read_text().splitlines()[:2]:
            print(j,probe(decode(compact(s))),round(time.monotonic()-t0,2),flush=True)
