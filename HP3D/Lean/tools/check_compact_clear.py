"""Replay the clearance facts on physical arcs and check all sixteen additional terms."""
from ast import literal_eval
from pathlib import Path
import re
from clearance_overlap_checks import RAW
from paired_cubic_checks import retained
from slot_cubic_checks import physical

if not __debug__:
    raise RuntimeError("Enable assertions")

DIR = Path(__file__).resolve().parents[1]/"HP3D"


def check(folder=DIR):
    rows = (folder/"CompactClearRows.lean").read_text()
    extra = literal_eval(rows.split("def more : List Row := ")[1].split("\n\n")[0])
    _, old = retained()
    assert len(old) == 116 and len(extra) == 16
    assert old | {tuple(sorted(ix)): c for c, ix in extra} == RAW

    labels, arcs, n = physical((27,29,30,31,39,40,42,61,63,120,121,122,123,170,171,174,175,176,177))
    count = 0
    for hand in ("Left","Right"):
        src = (folder/f"CompactClear{hand}.lean").read_text()
        for name, text in re.findall(r"def (\w+) : Dual.Bound := ⟨(\[.*?\]),",src):
            pairs = literal_eval(text)
            costs = [sum(c*z[j] for c,j in pairs) for z in labels]
            # Compute fresh backward potentials in the original physical graph.
            for sign in ((1,-1) if name+".tight" in src else (1,)):
                pot = [0]*n
                for _ in range(n):
                    old = pot.copy()
                    for a,b,k in arcs:
                        pot[a] = min(pot[a],pot[b]+sign*costs[k])
                    if pot == old:
                        break
                assert all(pot[a] <= pot[b]+sign*costs[k] for a,b,k in arcs), (hand,name,sign)
                count += 1
    assert count == 50
    print(len(RAW), "slot terms,", count*len(arcs), "physical arc inequalities")


if __name__ == "__main__":
    check()
