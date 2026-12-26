"""Same left/right drift witnesses as escape.py, linear stack maintenance.
Keep the slow routine as a specification, and replay every positive match
with the independent checkEscape from escape.py."""
from escape import mustStop,stream,checkEscape
def witness(t,p,q,cap=512):
    assert mustStop(p,q)
    keys=[{},{}]
    stacks=[[],[]]
    for j,(x,s,l,r) in enumerate(stream(t,p,q,cap)):
        for a in range(2):
            sign=2*a-1
            key=(s,(r if a else 2*l+(r&1)))
            curr,store=stacks[a],keys[a]
            while curr and curr[-1][0]*sign>x*sign:
                _,kt=curr.pop()
                del store[kt]
            if key in store:return p,q,store[key],j,sign
            curr.append((x,key))
            store[key]=j
def escape(t,cap=512):
    for p,q in [(1,2),(2,4),(4,7),(9,2),(1,3),(2,9),(1,6),(2,8),(3,8),(6,5),(3,11),(4,13)]:
        if mustStop(p,q):
            w=witness(t,p,q,cap)
            if w:
                assert checkEscape(t,w)
                return w
if __name__=='__main__':
    import escape as spec
    from recheck18 import readLog,decode,compact
    from random import Random
    for s in Random(82).sample(readLog('active-all.log'),180):
        t=decode(compact(s))
        assert escape(t,420)==spec.escape(t,420)
    print('Matches baseline')