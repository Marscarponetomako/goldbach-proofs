"""A separate arbitrary-precision checker for remaining machines.
Only valid rejection: an unavoidable requested goal is provably absent.
Deadlines NEVER imply refusal. States A,B are the entry and halt.
"""
from pathlib import Path
from math import isqrt
from collections import Counter
def pr(n):return n>1 and all(n%i for i in range(2,isqrt(n)+1))
def C(p,q):return (0,0,((1<<(p+q+3))-1)^(1<<(p+1)))
def target(p,q):
    if p==0:return C(2,2)
    if p==1:return (1,1,(1<<(q+2))-2)
    return C(p+q,2) if pr(p) and pr(q) else C(p-1,q+1)
def decode(t):
    ms=[]
    for row in t.split():
        for j in [0,3]:
            a,b,c=row[j:j+3]
            if a=='-':ms.append(None)
            else: ms.append((ord(c)-65,b=='R',int(a)))
    return ms
def words(n,m):
    s={0}
    while n:s.add(n&m);n>>=1
    return s
def closed(t,src,dst,k=3,cap=3000):
    mask=(1<<k)-1
    q,l,r=src
    L=words(l>>1,mask);R=words(r>>2,mask)
    seen={(q,l&mask,r&1,(r>>1)&mask)}
    dest=(dst[0],dst[1]&mask,dst[2]&1,(dst[2]>>1)&mask)
    if dest in seen:return False
    while len(seen)<=cap:
        lens=len(seen)+len(L)+len(R)
        for s,l,b,r in list(seen):
            v=t[2*s+b]
            if v is None:continue
            z,d,w=v
            stay,adv,own,other=(l,r,L,R) if d else (r,l,R,L)
            own.add(stay)
            a=(w+(stay<<1))&mask
            for f in (adv>>1,(adv>>1)+(1<<(k-1))):
                if f in other:
                    new=(z,a,adv&1,f) if d else (z,f,adv&1,a)
                    if new==dest:return False
                    seen.add(new)
        if len(seen)+len(L)+len(R)==lens:return True
    return False

def trial(t,src,dst,cap=320,big=4):
    seen=set()
    s,l,r=src
    for i in range(cap+1):
        pos=(s,l,r)
        if i and pos==dst:return None
        if pos in seen:return i,'repeat'
        seen.add(pos)
        v=t[2*s+(r&1)]
        if v is None:return i,'halt'
        if i in (4,17,64,160,320,800,1600,4096,16384) or i==cap:
            for m in range(1,big+1):
                if closed(t,pos,dst,m):return i,'cps'+str(m)
        s,d,w=v
        if d:l,r=(l<<1)+w,r>>1
        else:l,r=l>>1,((r>>1)<<2)+(w<<1)+(l&1)
    return None
def check(t,cap=320,big=4,extra=0):
    tests=[(1,2),(1,3),(2,2),(2,4),(4,2),(3,3),(2,3),(4,3),(1,5),(3,4),(2,7),(4,7),(9,2),(3,2),(2,9),(1,6),(3,5)]
    if extra:tests.extend([(p,n-p) for n in range(3,extra+1) for p in range(1,n-1)])
    for p,q in tests:
        v=trial(t,C(p,q),target(p,q),cap,big)
        if v:return (p,q,*v)
    starts=[trial(t,(s,0,0),C(2,2),cap,big) for s in range(len(t)//2)]
    if all(starts):return (0,0,0,'boot',starts)
def tables():
    for p in sorted(Path('.').glob('five-*.txt')):
        for line in p.read_text('ascii').splitlines():
            if line.startswith('unresolved ') and len(line.split())==6:
                yield line.split(' ',1)[1].strip()
if __name__=='__main__':
    import sys
    tabs=list(tables())
    print(len(tabs),'tables',flush=True)
    counts=Counter();rem=[]
    for j,t in enumerate(tabs):
        res=check(decode(t),*map(int,sys.argv[1:]))
        if res:counts[res[3]]+=1
        else:rem.append(t)
        if j%500==499:print(j,counts,len(rem),flush=True)
    print(counts,len(rem))
    Path('openfive.txt').write_text('\n'.join(rem))
    print(*rem[:4],sep='\n')
