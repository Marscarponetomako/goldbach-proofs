"""Read the exact rows from the Lean modules and replay the two short prefixes.

Uses absolute coordinates, unlike the relative tapes in Lean. Endpoints of the
two traces are compared relative to their respective heads. No solver or
download is required. Use normal Python with assertions enabled.
"""
import re
from pathlib import Path
from checkboot import TM, M, pair, verify

here = Path(__file__).resolve().parent

def read_table(file, name):
    text = (here / file).read_text(encoding="utf8")
    raw = text.split("def " + name + " : Machine 18 := ![", 1)[1].split("]", 1)[0]
    fields = re.findall(r"none|some \((?:true|false), (?:true|false), \d+\)", raw)
    assert len(fields) == 36
    def parse(op):
        if op == "none":
            return "---"
        w, d, s = op[6:-1].split(", ")
        return str(int(w == "true")) + ("R" if d == "true" else "L") + chr(65 + int(s))
    vals = [parse(op) for op in fields]
    return " ".join(vals[j]+vals[j+1] for j in range(0,36,2))

def reach_port(machine, q, steps):
    used = set()
    for t,x,s,tape,op in machine.walk(pair(2,q), limit=steps):
        if t == steps:
            assert op == "---"
            return x,s,{i-x for i in tape},used
        assert op != "---"
        used.add((s,x in tape))
    raise AssertionError("an unknown cell was read too early")

def check(i):
    rows = read_table("PulseBarrier.lean", f"mirror{i}")
    tm = TM(rows)
    known = {k for k,v in tm.tm.items() if v != "---"}
    x,s,left,used = reach_port(tm,7,327)
    y,r,right,also = reach_port(tm,9,372)
    assert len(known) == 23 and known == used == also
    assert (x,s,y,r) == (13,"O",12,"P")
    assert 0 not in left and -1 not in left and 0 in right
    # O0 = 1Lu writes a one, then changes the origin by minus one.
    shifted = {v+1 for v in left | {0}}
    assert shifted == right - {0}
    assert shifted == {-12,-10,-8,-7,-6,-5,-4,-3,-1,1}
    print(f"mirror{i}: both prefixes read the same 23 fixed cells. OK.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to enable the checks.")
    for i in range(4):
        check(i)
    assert read_table("Boot18M.lean","T").split() == M.split()
    verify(24)
