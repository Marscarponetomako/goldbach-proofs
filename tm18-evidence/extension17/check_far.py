"""Independent least fixed point for proofs of unreachability.
Finite, zero-padded binary tapes. The control state and DFA on the back half
are exact on actual runs; the nondeterminism can only add paths."""
from itertools import product
from pathlib import Path
from collections import defaultdict,Counter
from second import C, target,decode,tables

def cert(t,p,q,mirror,ds):
    n=len(t)//2
    assert 1<=len(ds)<=9 and all(len(a)==2 and all(0<=x<len(ds) for x in a) for a in ds) and ds[0][0]==0
    states=range(len(ds))
    def rep(z):
        s,l,r=z
        if mirror:
            l,r=r>>1,2*l+(r&1)
        a=0
        for b in bin(l)[2:]:
            a=ds[a][int(b)]
        return (a,s),list(map(int,bin(r)[2:][::-1]))
    dest,word=rep(target(p,q))
    tr=defaultdict(set)
    x=dest
    for i,b in enumerate(word):
        tr[x,b].add(i)
        x=i
    final=x
    tr[x,0].add(x)
    clauses=[]
    for i,v in enumerate(t):
        if v is None:continue
        j,d,w=v
        s,b=divmod(i,2)
        if d!=mirror:
            for u in states:tr[(u,s),b].add((ds[u][w],j))
        else:
            for u,c in product(states,(0,1)):
                clauses.append((((ds[u][c],s),b),((u,j),c),w))
    while True:
        extra=[]
        for end,source,bit in clauses:
            for mid in list(tr[source]):
                for z in tr[mid,bit]:
                    if z not in tr[end]:
                        extra.append((end,z))
        if not extra:break
        for end,z in extra:tr[end].add(z)
    for start in ([C(p,q)] if p else [(s,0,0) for s in range(n)]):
        s,word=rep(start)
        curr={s}
        for c in word:
            curr={y for x in curr for y in tr[x,c]}
        while True:
            nxt=curr|{y for x in curr for y in tr[x,0]}
            if curr==nxt:break
            curr=nxt
        if final in curr:return False
    return True
def verify(ledger='far857.txt', expected=None):
    expected=list(tables()) if expected is None else expected
    got=Path(ledger).read_text('ascii').splitlines()
    assert len(got)==len(expected) and len(got)>0
    count=Counter()
    for j,row in enumerate(got):
        i,text,label,p,q,v,d,data=row.split()
        assert int(i)==j and expected[j].replace(' ','')==text and label=='W'
        assert v in ('0','1') and len(data)==2*int(d)
        assert (int(p),int(q))==(0,0) or int(p)>=1 and int(q)>=2
        desc=[tuple(map(int,data[k:k+2])) for k in range(0,len(data),2)]
        assert cert(decode(expected[j]),int(p),int(q),int(v),desc),row
        count[d]+=1
    print('verified',len(got),'by size:',sorted(count.items()))
if __name__=='__main__':verify()
