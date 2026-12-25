"""Independent cross-check, outside the Lean proof.

Read the committed Lean rule list, compare the price to window_sheet.terms
and the exact mask semantics to window_sheet.evaluate over the full graph.
Run from HP3D with PYTHONPATH=. python3 Lean/tools/check_side.py.
"""
from collections import Counter
from pathlib import Path
import re

from check_sheet_base import from_prices, shift_terms
import window_sheet as reference

SOURCE = "laterD firstD laterA firstA laterW firstW".split()
GATE = dict(any=None, center=1, before=1, after=1, emptyBefore=17,
            emptyAfter=17, emptyHere=17, runEnd=150, block=151, vacancy=152, vertical=153)
text = (Path(__file__).resolve().parents[1]/"HP3D"/"SideRules.lean").read_text()
pattern = r"⟨\.(\w+), \.(\w+), (true|false), \.(\w+), (\d+)⟩. -- (\d+), (\d+)"
rules = [(SOURCE.index(s), t, int(f == "true"), g, int(x), int(a), int(b))
         for s, t, f, g, x, a, b in re.findall(pattern, text)]
assert len(rules) == len(set(rules)) == 66


def audit_price():
    def mapped(items):
        return tuple(sorted(reference.col(p, j) for p, j in items))

    got = Counter()
    for x, event in from_prices():
        got[mapped(event)] += 2*x
    for x, event in shift_terms():
        got[mapped(event)] += x
    for _, _, fixed, g, value, src, tgt in rules:
        for i in (0, 1):
            keys = [(i, src), (1-i, tgt), (1-i, 96+fixed), (i, 98+fixed)]
            if GATE[g] is not None:
                keys.append((i, GATE[g]))
            got[mapped(keys)] += 2*value
    want = Counter()
    for x, event in reference.terms():
        want[tuple(sorted(event))] += x
    assert {k:v for k,v in got.items() if v} == dict(want)
    print(f"All {len(want)} signed coefficients agree, maximum degree {max(map(len, want))}")


def audit_row(path):
    row = reference.evaluate(path)
    gap, direction = zip(*path)
    d = [g == 2 and a == 0 for g, a in path]
    m = [bool(g or a) for g, a in path]
    t = [gap[i] == 1 and not m[i-1] for i in range(7)]
    f = [d[i] and not d[i-1] for i in range(7)]
    clear = [gap[i] < 2 and not d[i+1] and not (gap[i] == 1 and d[i-1] and d[i-2])
             for i in range(2, 5)]
    near = not m[3] and (not m[4] or gap[4] == 1)
    assert list(row[96:100]) == [near and not m[2], near, all(clear), all(clear[1:])]
    run_end = m[2] and not m[3]
    block = m[2] or m[3]
    safe = bool(gap[3] and not f[3] and not t[3])
    assert list(row[150:154]) == [run_end, block, block and not safe, m[3] and t[3] or run_end]
    src = 6 if not d[3] else (0 if d[4] else 4 if gap[4] == 1 else 2)+f[3]
    # A released owner must be matched in the appropriate direction
    # and its own successor cannot be an unmatched long.
    left = gap[2] == 2 and direction[2] == 1 and not d[3]
    right = gap[4] == 2 and direction[4] == -1 and not d[5]
    assert not (left and right and not gap[3])
    never = m[3] and gap[3] == 0 and not left and not right
    one = gap[3] == 1
    classes = dict(owner=never and m[4] and m[2], freeOwner=never and m[4] and not m[2],
                   first=f[3], firstOne=f[3] and gap[4] == 1,
                   firstLong=f[3] and gap[4] != 1,
                   lateLong=d[3] and not f[3] and gap[4] != 1,
                   endAfter=one and not m[4] and d[2],
                   endOther=one and not m[4] and m[2] and not d[2],
                   afterD=one and d[2], fresh=t[3], alone=t[3] and not m[4],
                   busy=one and m[2] and not d[2])
    for s, region, fixed, gate, value, a, b in rules:
        assert row[a] == (s == src), (a, path)
        if region != "main":
            expected = classes[region]
        else:
            first = s % 2
            known = first or not m[2]
            short, double = s >= 4, s < 2
            price = 2 if short else 6 if s in (2,3) or known and not m[4] else 3
            test = "any"
            if gap[3] == 0:
                if s != 0 or not m[4]:
                    test = "before" if left else "after"
            elif one:
                if short:
                    if first and not m[2]:
                        test = None
                    elif first and d[2]:
                        test = "emptyBefore"
                elif not (double and m[4] and (not first or m[2])):
                    test = "before" if d[2] else None
            elif short and f[3]:
                test = None
            elif short and d[3] or f[3] and (first or s in (2,3)):
                test = "center"
            expected = m[3] and (known, test, price) == (fixed, gate, value)
        assert row[b] == expected, (b, path, expected, row[b])


if __name__ == "__main__":
    audit_price()
    paths = reference.windows()
    for path in paths:
        for i, sign in enumerate((1, -1)):
            audit_row([(v[0], sign*v[i+1]) for v in path[::sign]])
    print(f"Side masks agree on {len(paths)} windows in both directions")
