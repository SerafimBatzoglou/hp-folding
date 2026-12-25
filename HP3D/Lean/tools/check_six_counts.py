"""Read the 342-term selection and all signed count tests directly from Lean."""
from ast import literal_eval
from collections import Counter
import re
from check_paired_rows import ROOT, rows
from fourth_run_profile import graph
from paired_cubic_checks import retained
from six_payment_checks import selection, signed

if not __debug__:
    raise RuntimeError("Enable assertions")


def compare():
    old,extra = selection()
    original,slots = retained()
    earlier = rows("Reduction","losses")+rows("SlotBase","base")+rows("PairedRows","runs")
    earlier += rows("FourRows","fours")+rows("ClearRows","more")
    chosen = {tuple(ids):k for k,ids in earlier} | slots
    assert len(original) == 244 and len(chosen) == 255
    added = rows("SixRows","added")
    data = chosen | {tuple(ids):k for k,ids in added}
    assert len(added) == 87 and len(data) == 342 and data == old | extra
    print("342 selected products with all coefficients and repeated indices")

    arcs = graph()
    assert len(arcs) == 2621
    for name,offset in (("Left",0),("Right",286)):
        src = (ROOT/f"CompactSix{name}.lean").read_text()
        records = re.findall(r"def (\w+) : Dual.Bound := ⟨(\[.+?\]),(\d+),(0x[0-9a-f]+)⟩",src)
        ref = Counter(zip(*(signed(z,offset) for _,_,z in arcs),strict=True))
        got = Counter()
        for label,terms,bits,d in records:
            coeff = literal_eval(terms)
            phi = [(int(d,16) >> (int(bits)*j)) % (2**int(bits)) for j in range(784)]
            vals = tuple(sum(w*z[k] for w,k in coeff) for _,_,z in arcs)
            assert all(phi[b]-phi[a]<=c for (a,b,_),c in zip(arcs,vals,strict=True))
            got[vals] += 1
            if f"{label}.tight" in src:
                assert all(phi[b]-phi[a]==c for (a,b,_),c in zip(arcs,vals,strict=True))
                got[tuple(-v for v in vals)] += 1
            else:
                assert f"{label}.check" in src
        assert len(records) == 30 and sum(got.values()) == 46 and got == ref
        print(name,46*len(arcs),"individual signed arc checks")


if __name__ == "__main__":
    compare()
