"""Regenerate the untrusted list of candidate products for Lean.

Run with PYTHONPATH=. python3 Lean/tools/make_side.py from HP3D.
The index comments identify the source and target masks in window_sheet.
"""
from pathlib import Path
import blocked_owner
import exchange_side
import near_slots

SOURCE = "laterD firstD laterA firstA laterW firstW".split()
TARGET = dict(enumerate("owner freeOwner lateLong firstLong firstOne endAfter endOther".split(), 143))
TARGET.update({5: "first", 7: "fresh", 43: "afterD", 156: "alone", 157: "busy"})


def products():
    for j, (i, fixed, gate, value) in enumerate(near_slots.CASES, 106):
        yield 100+i, j, SOURCE[i], "main", fixed, "emptyBefore" if gate == "empty" else gate, value
    for i, j, fixed, g, shift, value in blocked_owner.RULES:
        gate = {150: "runEnd", 151: "block", 152: "vacancy", 153: "vertical", None: "any",
                17: {-1: "emptyAfter", 0: "emptyHere", 1: "emptyBefore"}[shift]}[g]
        yield i, j, SOURCE[i-100], TARGET[j], fixed, gate, value
    for i, j, fixed, guard in exchange_side.RULES:
        yield i, j, {27: "laterD", 154: "firstA", 155: "laterA"}[i], TARGET[j], fixed, \
            "emptyBefore" if guard else "any", 2


if __name__ == "__main__":
    rows = list(products())
    assert len(rows) == 66
    out = Path(__file__).resolve().parents[1]/"HP3D"/"SideRules.lean"
    lines = ["module", "", "public import HP3D.SideAlphabet", "",
             "/-! Candidate rules from tools/make_side.py. All claims are checked in Lean. -/",
             "@[expose] public section", "namespace HP3D.Profile.Scene.Side.Table", "",
             "def rules : List Rule := ["]
    for k, (a, b, s, t, fixed, g, n) in enumerate(rows):
        sep = "," if k+1 < len(rows) else "]"
        lines.append(f"  ⟨.{s}, .{t}, {str(fixed).lower()}, .{g}, {n}⟩{sep} -- {a}, {b}")
    lines.extend(["", "end HP3D.Profile.Scene.Side.Table", ""])
    out.write_text("\n".join(lines))
