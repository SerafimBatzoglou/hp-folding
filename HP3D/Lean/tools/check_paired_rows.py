"""Compare the 237-row selection in Lean with the written paired proof."""
from ast import literal_eval
from pathlib import Path
import re

from paired_cubic_checks import retained
from window_sheet import terms

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]/"HP3D"


def rows(file, key):
    text = (ROOT/f"Compact{file}.lean").read_text().split(f"def {key} : List Row := ")[1]
    return literal_eval(text.split("\n\n")[0])


def main():
    full = {tuple(sorted(ids)):k for k,ids in terms()}
    old, near = retained()
    tab = (ROOT/"CompactPairedRows.lean").read_text()
    short = rows("Reduction","losses")+rows("SlotBase","base")+rows("PairedRows","runs")
    assert len(short) == 121
    slots = {}
    for i,j in [(0,286),(286,0)]:
        for c,k,l,t,u in re.findall(r"⟨(\d+),(\d+),(\d+),(true|false),\.(\w+)⟩",tab):
            off = int(t == "true")
            key = [i+int(k),j+int(l),i+120+off,j+122+off]
            key += {"single":[],"mass":[j+25],"blank":[j+41]}[u]
            slots[tuple(sorted(key))] = int(c)
    assert len(slots) == 116 and near == slots
    chosen = {tuple(ids): k for k,ids in short} | slots
    assert len(chosen) == 237
    assert all(old[key] == full[key] == c for key,c in chosen.items())
    assert all(c > 0 for key,c in full.items() if key not in chosen)
    print("The seven unused positive terms are", sorted(old.keys()-chosen.keys()))
    extra = rows("FourRows","fours")
    assert extra == [(10,[44,355]), (10,[69,330])]
    assert all(tuple(ids) not in old and k == full[tuple(ids)] for k,ids in extra)
    print("The four-price selection adds both payments for runs of exactly four")


if __name__ == "__main__":
    main()
