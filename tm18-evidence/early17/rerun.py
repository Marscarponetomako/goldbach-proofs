from pathlib import Path
import subprocess,sys,shutil
from check_far import verify
def compact(a):
    return ' '.join(a[i:i+6] for i in range(0,len(a),6))

def verify_batch(prefix='simple5-', ledger='final5.txt'):
    raw=[]
    explored=0
    for i in range(12):
        lines=Path(prefix+str(i)+'.txt').read_text('ascii').splitlines()
        n=lines[-1].split()
        assert n[0]=='Full' and n[2]=='Unknown' and int(n[3])==len(lines)-2 and lines[-2].startswith('Visits ')
        explored+=int(n[1])
        for tab in lines[:-2]:
            assert len(tab)==30 and tab[6:9]=='---'
            assert 4*(ord(tab[5])-65)+2*(tab[4]=='R')+int(tab[3])==i
            raw.append(tab)
    print('Completed candidate tables after structural and trajectory pruning:',explored,'remaining:',len(raw))
    if not Path(ledger).exists():
        exe=Path('./far.exe' if sys.platform=='win32' else './far').resolve()
        out=subprocess.run([str(exe),'1','5','17'],text=True,capture_output=True,check=True,input='\n'.join(raw)+'\n')
        Path(ledger).write_text(out.stdout,'ascii')
    verify(ledger,[compact(a) for a in raw])
if __name__=='__main__':verify_batch()
