"""A permutation of state names, on both sources and destinations.
Based on the Dec 26 Sesame7 comment in goldbach-proofs/discussions/9250.
D0 = 0RO is the explicit two-segment link. Entry O, halt C reading 0.
"""
from pathlib import Path
import re
abc='ABCDEFGHIJKLMNOPQR'
table='''A 1RA 1RK    B 0LM 0RB    C --- 1RD
D 0RO 0RB    E 0RN ???    F 0RF 1LM
G 0LG 1LH    H 0LH 0LI    I 0RA 1RL
J ??? 1RC    K 1RE 1RD    L 0RL 1RF
M 1LG 1RB    N 0RN 0RB    O ??? 0RJ
P ??? ???    Q ??? ???    R ??? ???'''
entries=table.split()
T={k:entries[3*i+1:3*i+3] for i,k in enumerate(entries[::3])}
assert ''.join(T)==abc
def rename(T,order):
    h=dict(zip(abc,order))
    assert sorted(h.values())==list(abc)
    V={h[k]:[a[:2]+h.get(a[-1],a[-1]) for a in ss] for k,ss in T.items()}
    return ' '.join(''.join(V[k])for k in abc)
old=rename(T,'ABEDCFGHIJKLMNOPQR')
raw=rename(T,'CDBFEGHIJKLMNOAPQR').replace(' ','')
assert raw==re.search('const char\\* raw="(.*?)"',Path('project.c').read_text()).group(1)
assert raw.count('???')==9 and raw.count('---')==1
assert raw[6:9]=='---' and raw[-18:]=='?'*18
if __name__=='__main__':
    print(old)
    print(raw)
    print('7 assignable slots without R; 68^7=',68**7,'or 69^7=',69**7)
