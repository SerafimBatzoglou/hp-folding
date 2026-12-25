"""Independent checks of the literal visit compiler.

Recover runs and maximal alternating components using only the
assembled letters. Test the predicted absolute indices afterwards.
"""
from itertools import product
import re


def visit(left, right):
    return "PH"*left + "H" + "HP"*right


def inspect(widths, spaces):
    parts = []
    spans = []
    offsets = []
    joins = []
    off = 0
    for idx, (l, r) in enumerate(widths):
        if idx:
            gap = spaces[idx-1]
            if not gap:
                joins.append((off-1, off))
            parts.append("P"*gap)
            off += gap
        word = visit(l, r)
        assert word[::-1] == visit(r, l)
        mid = off+2*l
        offsets.append(mid)
        spans.extend([(off, mid), (mid+1, off+len(word))])
        off += len(word)
        parts.append(word)
    word = "".join(parts)
    actual = [m.start()+1 for m in re.finditer("HHH", word)]
    assert actual == offsets
    assert word.count("H") == sum(l+r+1 for l, r in widths)
    # Cut the entire word at every equal-letter step. Ignore singletons.
    cuts = [0] + [i+1 for i in range(len(word)-1) if word[i] == word[i+1]] + [len(word)]
    found = [(i, j) for i, j in zip(cuts, cuts[1:]) if j-i > 1]
    assert spans == found
    tips = {i if word[i] == "P" else j-1 for i, j in found}
    assert all({word[i], word[j-1]} == {"H", "P"} for i, j in found)
    assert joins == sorted((i, i+1) for i in tips if i+1 in tips)
    missing = [(a, b) for a, b in zip(found[::2], found[1::2])
               if a[0]-1 not in tips or b[1] not in tips]
    assert len(missing) <= 2*(1+sum(s > 0 for s in spaces))


if __name__ == "__main__":
    widths = [(a, b) for a in range(1, 4) for b in range(1, 4) if a != b]
    count = 0
    for length in range(1, 5):
        for stream in product(widths, repeat=length):
            for gaps in product((0, 1, 4), repeat=length-1):
                inspect(stream, gaps)
                count += 1
    q = 216
    base = 5000+10*q
    for i in range(q):
        a, b = base+(i-1) % q, base+i
        for pair in ((a, b), (b, a)):
            inspect([pair], [])
    print(count, "short assemblies and", 2*q, "full-width signed visits passed")
