"""Regression against the Python row optimizer. The Lean proof does not use this script."""
from fractions import Fraction
from pathlib import Path
from re import findall
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
import row_bands

def check():
    source = (ROOT / "CubicHP" / "TilePrices.lean").read_text()
    data = findall(r"\| \.(\w+)\s+=> ⟨([\d,\s]+)⟩", source)
    names = set()
    keys = set()
    t = Fraction(921, 10000)
    checks = 0
    changes = {9:3, 45:3, 65:2, 80:3, 100:2, 150:3}
    for name, values in data:
        u, *prices = map(int, values.split(","))
        key = (u, "return") if name == "return15" else u
        assert key not in keys and name not in names
        keys.add(key)
        names.add(name)
        assert prices == [table.get(key, table[u]) for table in row_bands.TABLES]
        for d in range(-3, 4):
            for twice in range(64):
                if u in changes:
                    if (twice, d) != ((2*u+34)//35, changes[u]):
                        continue
                elif (twice-d)%2 or twice < abs(d) or 35*twice-5*abs(d) < 2*u:
                    continue
                if d < 0 and (u in (50, 85, 120) or name == "return15"):
                    continue
                gain = Fraction(twice, 2)
                assert gain >= t*abs(d)
                for i, price in enumerate(prices):
                    delta = d if i%2 else -d
                    ends = (0,1) if i<2 else (1,2)
                    for a in ends:
                        assert price <= 24*gain + a*delta
                    if i>=2:
                        b = (Fraction(1,2)-t)/5 if i==3 else Fraction(1,6)-t
                        assert price*b/2 <= gain + t*delta
                    checks += 1
    assert keys == set().union(*row_bands.TABLES) and len(names)==14
    print(len(keys), "columns match all four Python tables,", checks, "price checks")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
