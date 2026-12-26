from second import *
def fingerprint(p,q,fence):
    n=p+q
    while n<=fence:
        if not any(pr(i) and pr(n-i) for i in range(2,p+1)):return n
        p=n;n+=2
    # Every subsequent target has size strictly > fence and this parity.
    return -(2+n%2)

def feasibleStop(fp,s,l,r,fence):
    if s!=1 or l!=1 or r<=0:return False
    n=r.bit_length()-1
    if r!=(1<<(n+1))-2:return False
    return fp==n if fp>=0 else n>fence and n%2==(-fp)%2

def matchRuns(t,fence=12,cap=120):
    seen={}
    for n in range(3,fence+1):
        for p in range(1,n-1):
            q=n-p
            fp=fingerprint(p,q,fence)
            s,l,r=C(p,q)
            for j in range(cap+1):
                key=s,l,r
                if key in seen:
                    if seen[key]!=fp and max(seen[key],fp)>=0:return ('collision',p,q,j,fp,seen[key])
                    break
                seen[key]=fp
                v=t[2*s+(r&1)]
                if v is None:
                    if not feasibleStop(fp,s,l,r,fence):return ('badstop',p,q,j)
                    break
                s,d,w=v
                if d:l,r=2*l+w,r>>1
                else:l,r=l//2,(r//2)*4+2*w+l%2
    return None
if __name__=='__main__':
    from sys import argv
    counts=Counter();open=[]
    for tab in tables():
        v=matchRuns(decode(tab),*map(int,argv[1:]))
        counts[v[0] if v else 'open']+=1
        if not v:open.append(tab)
    print(counts)
    Path("aftermatch.txt").write_text('\n'.join(open))
