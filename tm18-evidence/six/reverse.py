from second import *
def revTable(t):
    iv=[[] for _ in t[::2]]
    for i,v in enumerate(t):
        if v:
            s,d,w=v
            iv[s].append((i//2,d,w,i%2))
    return iv
def rev(t,goal,srcs,cap=128):
    iv=revTable(t)
    found={goal}
    stack=[goal]
    while stack and len(found)<=cap:
        q,l,r=stack.pop()
        for s,d,w,b in iv[q]:
            if d:
                if l%2!=w:continue
                pred=(s,l>>1,(r<<1)+b)
            else:
                if (r>>1)%2!=w:continue
                pred=(s,(l<<1)+(r&1),(r>>2)*2+b)
            if pred in srcs: return None
            if pred not in found:
                found.add(pred);stack.append(pred)
    if not stack:return len(found)
def reverseTest(t,cap=128,num=6):
    tests=[(0,0),(1,2),(2,2),(2,4),(2,3),(1,3),(3,3),(2,7),(4,2),(4,3),(1,5),(3,4),(4,7),(9,2),(3,2),(2,9),(1,6),(3,5)]
    for p,q in tests[:num]:
        srcs={(s,0,0) for s in range(len(t)//2)} if p==0 else {C(p,q)}
        r=rev(t,target(p,q),srcs,cap)
        if r:return p,q,r
if __name__=='__main__':
    from sys import argv
    counts=Counter()
    for tab in tables():
        v=reverseTest(decode(tab),*map(int,argv[1:]))
        counts[v[:2] if v else 'open']+=1
    print(counts)
