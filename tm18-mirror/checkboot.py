"""Independent absolute-tape verifier of BOOT18M.md proof obligations (no imports from other research).
Rows A..R, 0 before 1. '---' is halt. Renumber K as state 0 for the frozen blank convention.
The proposed table fails the DP branch. This is a verified near miss, NOT a solution.
"""
import sys
from collections import Counter
M='''0RK1RA 0LM0RB ---0RB 1LJ1LQ 0LP1LE 1LM0RF 1LG0LH 1LI1LH 0RA0RL
1LQ1RJ 1RP1RN 1RF1RL 0LG1RC 0RB0RN 0RJ0RM 0RO1LD 1LE0LR 0RO1LR'''
class TM:
 def __init__(self,m=M):
   rows=m.split()
   assert len(rows)==18 and all(len(s)==6 for s in rows)
   self.tm={(chr(i+65),j):row[3*j:3*j+3] for i,row in enumerate(rows) for j in [False,True]}
 def walk(self,v,s='O',limit=10000):
    v=set(v);x=0
    for i in range(limit+1):
        k=self.tm[s,x in v]
        yield i,x,s,v,k
        if k=='---':return
        if k[0]=='1':v.add(x)
        else:v.discard(x)
        s=k[2];x+=1 if k[1]=='R'else -1
def pair(p,q,y=0):return set(range(y,y+p+q+3))-{y+p+1}
def d(n):return next(n//j for j in range(2,n+1) if n%j==0)
def trial(n,tm):
 v0=set(range(n+1))|{-2,n+2}
 count=0
 for i,x,s,v,k in tm.walk(v0,limit=5*n**3+1000):
    if s=='K':
       count+=1
       assert x==1+count
       r=n-(x-2)%(n-x+1)
       assert v==v0-{x-1,r},(n,i,x,r,sorted(v))
    if s=='P':
       assert x==n+2-d(n) and v==v0-{x-2}
       return i
 raise AssertionError(n)
def check(p,q,tm):
 e=p+q+2;fp=d(p);fq=d(q);dp=fp==fq==1
 for i,x,s,v,k in tm.walk(pair(p,q),limit=5*(p**3+q**3)+1000):
    if i and s=='O' and x in v:
      # Second-prime entry lies to the right of a nonempty prefix.
      if fp==1 and x==p+2 and v==pair(p,q)-{p-1}:continue
      if dp:
         assert x==p+2 and v==set(range(e+4))-{p-1,p+1,e},(p,q,i,x,sorted(v))
         return 'DP',i
      assert x==0 and v==pair(p-1,q+1),(p,q,i,x,sorted(v))
      return ('LC' if fp>1 else 'RC'),i
 raise AssertionError((p,q))
def verify(N=18):
 tm=TM()
 z=Counter()
 for i,x,s,v,k in tm.walk(set(),'K',limit=23):
   if i==23:assert x==-3 and s=='O' and v==pair(2,2,x);z['blank']+=1
 assert z['blank']==1 and tm.tm['C',False]=='---'
 for q in range(2,N+1):
   i,x,s,v,k=list(tm.walk(pair(1,q),limit=2))[-1]
   assert (i,x,s,k)==(2,2,'C','---') and v=={1}|set(range(3,4+q))
   z['unit']+=1;z['trialticks']+=trial(q,tm)
 for p in range(2,N+1):
   for q in range(2,N+1):
     case,i=check(p,q,tm)
     z[case]+=1;z['ticks']+=i
 # Exact fatal counterexample including all visits up to halt.
 for i,x,s,v,k in tm.walk(pair(2,2),limit=100):
    assert (s,v)!=('O',pair(4,2,x))
 assert (i,x,s,k)==(40,6,'C','---'),(i,x,s,k)
 print('cases for N',N,dict(z),'C22 fatal halt t=40, target never visited.')
if __name__=='__main__':verify(int(sys.argv[1])if len(sys.argv)>1 else 18)
