"""Verify stored terminal certificates. Optional --trees repeats only the w=0
17-state enumeration with an independently compiled project executable."""
import json,lzma,sys,subprocess,tempfile
from pathlib import Path
from collections import Counter
from runports import parse
from limited17 import verify
from sesame_norm import raw
if not __debug__:raise RuntimeError('Keep Python assertions enabled')
def run():
    exe=Path('project'+('.exe'if sys.platform=='win32'else '')).resolve()
    tree='--trees'in sys.argv
    with tempfile.TemporaryDirectory() as tmp,lzma.open('ledger.xz','rt',encoding='ascii') as f:
        proof={}
        total=0
        for j in range(64):
            a,stats,rows=json.loads(next(f))
            assert a==j and len(stats)==5
            records=[]
            for t,w in rows:
                assert len(t)==108 and t not in proof and t[102:]=='------'
                assert t[:3]==str(j&1)+('R' if j&2 else 'L')+chr(65+j//4)
                for k in range(0,102,3):
                    expected=raw[k:k+3]
                    if expected=='???':
                        assert t[k]in '01' and t[k+1]in 'LR' and 'A'<=t[k+2]<='Q'
                    else:assert t[k:k+3]==expected
                records.append('open '+t)
                proof[t]=w
            path=Path(tmp)/'shard.txt'
            path.write_text('\n'.join(records+stats)+'\n',encoding='ascii')
            n,b,_=parse(path)
            assert b==len(rows)
            total+=n
            if tree:
                with path.open('wb') as out:
                    subprocess.run([str(exe),'17','0',str(j)],stdout=out,check=True)
                got=path.read_text(encoding='ascii').splitlines()
                assert got[:-1]==records+stats[:-1]
                assert parse(path)[:2]==(n,b)
        assert not f.read().strip()
        assert (total,len(proof))==(1231128825,19524)
        counts=Counter(w[0] for w in proof.values())
        assert counts==Counter(exact=11217,dfa=5683,escape=2576,rev=48)
        if '--quick'not in sys.argv:verify(sorted(proof),proof)
        print('64 shards, complete assignments',total,'residual',len(proof),counts)
        print('PASS', 'ledger only' if '--quick'in sys.argv else 'certificates',
              'and rebuilt trees' if tree else '(C enumeration not rerun)')
if __name__=='__main__':run()
