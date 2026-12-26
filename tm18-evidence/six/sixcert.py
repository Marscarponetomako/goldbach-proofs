"""Verify all terminals of the 6-state enumeration. The human-readable
certificate for a table is one instruction and arguments, not a verdict.
Inputs and certificates are matched by line position. No timeouts as proof."""
from runsix import file,parse,splits
from recheck18 import verify
from escape import decode,compact,checkEscape,escape
from reverse import reverseTest
from collide import matchRuns
from pathlib import Path
from collections import Counter
import hashlib,json,sys,subprocess,zlib,time
root=Path('cert6')
def far(rows,lo,hi,nt=17):
    if not rows:return {}
    exe=Path('far'+('.exe' if sys.platform=='win32' else '')).resolve()
    lines=subprocess.run([str(exe),str(lo),str(hi),str(nt),'0','6'],input='\n'.join(rows)+'\n',capture_output=True,check=True,text=True).stdout.splitlines()
    assert len(lines)==len(rows)
    out={}
    for j,line in enumerate(lines):
        i,s,a,*args=line.split()
        assert int(i)==j and rows[j]==s
        if a=='open':continue
        assert a=='W'
        p,q,m,d,enc=args
        assert len(enc)==int(d)*2
        out[s]=['dfa',int(p),int(q),int(m),enc]
    return out
def generate(rows):
    good=far(rows,1,2)
    rest=[s for s in rows if s not in good]
    if rest:good.update(far(rest,3,3))
    for s in rest:
        if s in good:continue
        t=decode(compact(s))
        a=matchRuns(t,12,550)
        if a:good[s]=['exact',*a];continue
        a=escape(t,1200)
        if a:good[s]=['escape',*a];continue
        a=reverseTest(t,500,14)
        if a:good[s]=['rev',*a];continue
    for d in [4,5]:
        rest=[s for s in rest if s not in good]
        if rest:good.update(far(rest,d,d))
    for s in rest:
        if s in good:continue
        a=matchRuns(decode(compact(s)),18,550)
        if a:good[s]=['cross',*a]
    rest=[s for s in rest if s not in good]
    if rest:good.update(far(rest,6,6))
    return good
def ledger(path):
    x,y,sec=parse(path)
    rows=path.read_text('ascii').splitlines()[:-3]
    raw=('\n'.join(rows)+'\n').encode('ascii')
    key=hashlib.sha256(raw).hexdigest()
    assert len(rows)==y and len(set(rows))==y
    return (x,y,sec),rows,key
def readproof(path):
    return json.loads(zlib.decompress(path.read_bytes()))
def writeproof(path,op):
    target=path.with_suffix('.tmp')
    target.write_bytes(zlib.compress(json.dumps(op,separators=(',',':')).encode('ascii'),9))
    target.replace(path)
def verifyone(path,only=False):
    stat,rows,key=ledger(path)
    proof=root/(path.stem+'.z')
    if not rows:return stat,Counter()
    if not proof.exists():
        assert not only
        key0,values=readproof(proof.with_suffix('.incomplete')) if proof.with_suffix('.incomplete').exists() else (key,[None]*len(rows))
        assert key0==key and len(values)==len(rows)
        certs=generate([s for i,s in enumerate(rows) if not values[i]])
        values=[old or certs.get(s)for s,old in zip(rows,values)]
    else:
        key0,values=readproof(proof)
        assert key0==key
    assert len(values)==len(rows)
    good={s:v for s,v in zip(rows,values) if v}
    verify(list(good),good)
    missing=[s for s in rows if s not in good]
    if missing:
        if only:raise ValueError('Unsolved: '+str(path))
        proof.with_suffix('.unknown').write_text('\n'.join(missing)+'\n')
        writeproof(proof.with_suffix('.incomplete'),(key,values))
    elif not proof.exists():writeproof(proof,(key,values))
    c=Counter(v[0]for v in values if v)
    if missing:c['unresolved']=len(missing)
    return stat,c
def main(partial=False,only=False):
    if not only:root.mkdir(exist_ok=True)
    a=b=count=0; c=Counter();t=time.time()
    for j in splits():
        p=file(j)
        if partial and (not p.exists() or (root/(p.stem+'.z')).exists()):continue
        (x,y,z),v=verifyone(p,only)
        a+=x;b+=y;count+=1;c.update(v)
        if v.get('unresolved') or (y and y>=20000):
            print(j,y,v,'elapsed',int(time.time()-t),flush=True)
    print('parts',count,'full',a,'residual',b,'proved',dict(c),flush=True)
    if not partial:assert count==len(splits()) and not c['unresolved']
if __name__=='__main__':main('--partial' in sys.argv,'--only' in sys.argv)