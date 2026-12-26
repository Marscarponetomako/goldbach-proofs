"""Check extension certificates in a streaming pass. Python >= 3.10,
no external Python dependencies. Sources for optional C tree replay are
included but not automatically compiled or run. Run from the data folder.
--trees invokes only executables built locally by the checking party.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import permutations
from math import comb
import json,lzma,sys,os,re,subprocess
import contact_check
if not __debug__:raise RuntimeError("Keep assertions enabled")
states='ABRDEFGHIJKLMNOPQ'
moves='1RA1RK 0LM0RB 1LP1LR 1LQ1RD 0LP1LE 0RF1LM 0LG1LH 0LH0LI 0RA1RL 0LD0RD 1RN1RP 0RL1RF 1LG1RB 0RN0RB 0RJ1RL 0RO1LE 0LD0LR'
seq=list(permutations('S'+states,2))
def center(e,s):
    assert e!=s
    order=e+s+''.join(i for i in states+'S' if i not in (e,s))
    codes=dict(zip(order,'ABCDEFGHIJKLMNOPQR'))
    cells=dict(zip(states,moves.split()))
    v=''
    for u in order:
        for k in range(2):
            if u==s and not k:v+='---';continue
            if u=='S':v+='???';continue
            f=cells[u][3*k:3*k+3]
            v+=f[:2]+codes[f[2]]
    return v
def count(base,r):
    h=base.count('???')
    n=35-h
    assert len(base)==108 and base.count('---')==1 and base[6:9]=='---'
    return 72**h*sum(comb(n,j)*71**j for j in range(r+1))
def inside(t,base,r):
    assert len(t)==108 and t.count('---')==1 and t[6:9]=='---'
    assert re.fullmatch(r'([01][LR][A-R]){2}---([01][LR][A-R]){33}',t)
    return sum(base[j:j+3] not in ('???',t[j:j+3]) for j in range(0,108,3))<=r
def specs():
    for d in (2,3):
        for i,s in enumerate('S'+states.replace('O','')):
            yield 'sc17record%d'%d,i,'O',s,d,'revise19' if d==2 else 'sprint17'
    for i,(e,s) in enumerate(seq):
        if e!='O':yield 'free17record',i,e,s,2,'sprint17'
def stream(path,program,r,T,expect):
    child=None
    if '--trees' in sys.argv:
        exe=Path(program+('.exe' if sys.platform=='win32' else '')).resolve()
        child=subprocess.Popen([str(exe),str(r)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        child.stdin.write(T+'\n')
        child.stdin.close()
    try:
        with lzma.open(path,'rt',encoding='ascii') as inp:
            for row in inp:
                tab,reason=row.strip().split(' ',1)
                if child:assert child.stdout.readline().strip()=='open '+tab
                yield tab,reason
        if child:
            end=child.stdout.readline().strip().split()
            assert end[:4]==['Case','0','ball',str(r)]
            assert [int(v)for v in end[5:10:2]]==[expect['examined'],expect['covered'],expect['residual']]
            assert not child.stdout.read().count('open ')
            assert child.wait()==0
    finally:
        if child and child.poll()==None:child.terminate();child.wait()
def replay():
    assignments=Counter()
    residual=Counter()
    reasons={}
    direct={}
    seen=set()
    count_cases=Counter()
    for root,i,e,s,d,program in specs():
        assert (e,s,d) not in seen;seen.add((e,s,d))
        r=d-int(s!='S')
        U=center(e,s)
        p=Path(root)/('bay%d'%i)
        metadata=json.loads(p.with_suffix('.json').read_text('ascii'))
        path=p.with_suffix('.xz')
        assert metadata['case']==i and metadata['ball']==r and U==metadata['centre']
        assert count(U,r)==metadata['covered'] and 0<metadata['examined']
        assert sha256(path.read_bytes()).hexdigest()==metadata['proof_sha256']
        stats=Counter()
        seen_rows=set()
        for t,w in stream(path,program,r,U,metadata):
            assert inside(t,U,r) and w!='?'
            h=sha256(t.encode()).digest()
            assert h not in seen_rows
            seen_rows.add(h)
            if '--quick' not in sys.argv:contact_check.verify(t,w)
            stats[w[0]]+=1
        if d==2:direct[e,s]=seen_rows
        j='O3'if d==3 else 'O2' if e=='O' else 'other2'
        assert stats==metadata['by_kind'] and len(seen_rows)==metadata['residual']
        reasons.setdefault(j,Counter()).update(stats)
        assignments[j]+=count(U,r);residual[j]+=len(seen_rows);count_cases[j]+=1
        if len(seen_rows)>20000:print('checked',e,s,d,len(seen_rows),dict(stats),flush=True)
    assert seen=={(e,s,2)for e,s in seq}|{(e,s,3)for e,s in seq if e=='O'}
    assert assignments['O2']==398210688 and assignments['O3']==375371180928
    assert residual=={'O2':147,'other2':805,'O3':1031082}
    for j in sorted(assignments):print(j,count_cases[j],assignments[j],residual[j],dict(reasons[j]))
    print('Tables with possible unused halts',*[73**2*sum(comb(34,j)*72**j for j in range(d+1))for d in (2,3)])
    count_direct=0;D=set()
    for name in ('low','O','high'):
        reg=[]
        lines=Path('direct17-'+name+'.log').read_text('ascii').splitlines()
        for line in lines:
            if line.startswith('open '):reg.append(sha256(line[5:].encode('ascii')).digest());continue
            _,e,s,_,n,_,_,_,z=line.split()
            assert (e,s)not in D;D.add((e,s))
            assert int(z)==len(reg)==len(set(reg)) and set(reg)<=direct[e,s]
            assert int(n)==count(center(e,s),2-int(s!='S'))
            count_direct+=len(reg);reg=[]
        assert not reg
    assert D==set(seq) and count_direct==949
    print('Matched all 306 auxiliary direct cases and',count_direct,'residual rows.')
    print('PASS', 'metadata only' if '--quick' in sys.argv else 'Python certificates', 'plus compiled trees' if '--trees' in sys.argv else '(no C enumeration requested)')
if __name__=='__main__':replay()
