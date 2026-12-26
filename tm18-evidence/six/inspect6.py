"""Audit solver-free residual proofs in the six-state archive.
Python 3.10+. No installation. --diff requires a fresh enumeration in parts6.
An archive only checks residuals; to audit search coverage rebuild six.c.
"""
from runsix import splits,file,parse
from sixcert import readproof,root,ledger
from recheck18 import verify
from collections import Counter
from pathlib import Path
import hashlib,json,sys,lzma,time
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
bundle=Path('six-pack.xz')
def summary(p):
    a,b,_=parse(p)
    content=p.read_text(encoding='ascii').splitlines()
    fields=content[-1].split()
    assert fields[:4]==['Full',str(a),'Unknown',str(b)]
    return content[-3:-1]+[a,b],content[:-3]
def pack():
    if bundle.exists():raise FileExistsError(bundle)
    with lzma.open(bundle,'xt',encoding='ascii',preset=4,newline='\n') as out:
        for j in splits():
            f=file(j)
            check,rows=summary(f)
            _,_,digest=ledger(f)
            a,data=readproof(root/(f.stem+'.z')) if rows else (digest,[])
            assert digest==a and len(data)==len(rows)
            print(json.dumps([j,check,rows,a,data],separators=(',',':')),file=out)
def examine(diff=False,brief=False):
    c=Counter(); total=left=0
    digest=hashlib.sha256()
    with lzma.open(bundle,'rt',encoding='ascii') as src:
        for i,j in enumerate(splits(),1):
            ix,stat,rows,key,proofs=json.loads(next(src))
            assert list(j)==ix
            a,b=stat[-2:]
            assert a>=b>=0 and len(rows)==b and len(proofs)==b and len(set(rows))==b
            assert stat[0].split()[0]=='Visits' and stat[1].split()[0]=='ByTest'
            counts=list(map(int,stat[1].split()[1:]))
            assert sum(counts)==a and counts[0]==b
            assert all(len(s)==36 and s[6:9]=='---' and '---' not in s[9:] and '---' not in s[:6] for s in rows)
            assert hashlib.sha256(('\n'.join(rows)+'\n').encode('ascii')).hexdigest()==key
            if diff:assert (stat,rows)==summary(file(j)),j
            digest.update(json.dumps([ix,stat,key],separators=(',',':')).encode('ascii'))
            if not brief:verify(rows,dict(zip(rows,proofs,strict=True)))
            c.update(v[0] for v in proofs)
            total+=a;left+=b
            if i%768==0:print('parts',i,'of',len(splits()),'residual',left,flush=True)
        assert not src.read()
    assert i==4608 and total==357187995368 and left==2009995
    assert c==Counter(dfa=1974742,exact=30588,escape=4638,rev=25,cross=2)
    print('Ledger SHA256',digest.hexdigest())
    print('Tables',total,'residual',left,dict(c))
    print('Ledger only' if brief else 'All residual certificates verified')
if __name__=='__main__':
    if '--pack' in sys.argv:pack()
    examine('--diff' in sys.argv,'--quick' in sys.argv)
