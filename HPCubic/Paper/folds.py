"""Reconstruct the three plotted walks. Only the example's drawing cases are needed."""
from itertools import combinations, pairwise
from pathlib import Path
import json
import sys

from rows import TABLE, menu

HOME = Path(__file__).resolve().parent
SEGMENT = "HPHPPHPHPPHHH"
WORD = "HP" + SEGMENT + "PH"*11 + "HP"*12 + "H"
_, EDITS, PRICE = menu()


def rules():
    for line in (HOME/"menu.txt").read_text().splitlines():
        if line.startswith("T 0 0 "):
            tag, wait, *masks = map(int, line.split()[3:])
            yield tag, wait, masks


TESTS = list(rules())


def code(word, i, j):
    mid = [a for a in range(i+1, j) if word[a] == 'H']
    if not mid:
        return 0 if j-i == 2 else 10
    bits = 2*int(mid[0] == i+1) + int(mid[-1] == j-1)
    return TABLE[min(len(mid), 3)-1][bits]


def tile(word, parity, price=0):
    """Maximum-price tiling for one forward row. The word is parity balanced."""
    row = [i for i in range(parity, len(word), 2) if word[i] == 'H']
    codes = [code(word, i, j) for i, j in pairwise(row)]
    best = [(0, []) for _ in row]
    for i in range(len(codes)-1, -1, -1):
        best[i] = best[i+1]
        for tag, wait, masks in TESTS:
            j = i+len(masks)
            if j > len(codes) or any(not (m >> codes[i+r] & 1)
                                     for r, m in enumerate(masks)):
                continue
            if wait:
                while j < len(codes) and codes[j] > 1:
                    j += 1
                if j == len(codes):
                    continue
                j += 1
            value = PRICE[tag][price]+best[j][0]
            if value > best[i][0]:
                best[i] = value, [(i, j, tag)] + best[j][1]
    return row, codes, best[0]


def select(word):
    rows, bonuses = [], {}
    for parity, expected in enumerate([[(1, 4, 101)], [(0, 3, 117)]]):
        row, _, (_, plan) = tile(word, parity)
        assert plan == expected and len(row) == 16
        for start, _, tag in plan:
            _, offset, bonus, extra, dummy, _, _, cuts = EDITS[tag]
            assert not extra and not dummy and cuts == (1,)
            bonuses[row[start+offset]] = bonus
            del row[start+1]
        rows.append(row)
    merged = sorted(rows[0]+rows[1])
    q = len(rows[1])
    best = -1
    for shift in range(len(merged)):
        order = merged[shift:]+merged[:shift]
        even = [t for t in order[:q] if t%2 == 0]
        odd = [t for t in order[q:] if t%2 == 1]
        assert len(even) == len(odd)
        if len(even) < 5:
            continue
        n = (len(even)-3)//2
        tracks = [piece for arm in [even, odd] for piece in (arm[:n], arm[-n:])]
        active = {i: bonuses[i] for track in tracks for i in track[1:n-3] if i in bonuses}
        promised = 6*n-4+sum(active.values())
        if promised > best:
            best, result = promised, (tracks, active)
    return best, result


def walk(steps):
    """Uppercase letters are positive steps. Lowercase letters are negative."""
    points = [(0, 0, 0)]
    for step in steps:
        p = list(points[-1])
        p["XYZ".index(step.upper())] += 1 if step.isupper() else -1
        points.append(tuple(p))
    return points


def basic(length):
    assert length >= 2 and length%2 == 0
    a = (length-2)//2
    return "z"*a + "Y" + "Z"*a + "X"


# Rule 101 with u=2, t=5, c=7, d=10 and last marker at 12.
EXCHANGE = "zYxZXYzXyZYX"


def contacts(word, points):
    def distance(p, q):
        return sum(abs(x-y) for x, y in zip(p, q))
    assert len(word) == len(points) == len(set(points))
    assert all(distance(p, q) == 1 for p, q in pairwise(points))
    h = [i for i, letter in enumerate(word) if letter == "H"]
    return [(i,j) for i,j in combinations(h, 2)
            if j-i > 1 and distance(points[i], points[j]) == 1]


def circular():
    bound, (tracks, active) = select(WORD)
    assert bound == 30 and active == {2: 4}
    assert tracks == [[0, 2, 12, 14, 16], [24, 26, 28, 30, 32],
                      [37, 39, 41, 43, 45], [53, 55, 57, 59, 61]]
    # Two turns of length 8. Links of lengths 5 and 3 close the padded cycle.
    steps = (basic(2) + EXCHANGE + basic(2) + "YYYXyyZy" + "yx"*4 + "yyzYY"
             + "XY"*4 + "XYZZxxzy" + "xy"*4 + "xzX")
    cycle = walk(steps)
    assert len(steps) == len(WORD)+2
    assert cycle[-1] == cycle[0] and len(set(cycle[:-1])) == len(steps)
    for j, track in enumerate(tracks):
        o, b = divmod(j, 2)
        for i, time in enumerate(track):
            r = 4-i if b else i
            assert cycle[time] == (r+int(o != b), r, b)
    assert cycle[2:15] == [(x+1, y+1, z) for x, y, z in walk(EXCHANGE)]
    return cycle[:len(WORD)]


def examples():
    assert WORD[2:15] == SEGMENT
    data = {}
    short = walk(basic(2)+basic(8)+basic(2))
    for key, word, coords in (("basic", SEGMENT, short),
                              ("exchange", SEGMENT, walk(EXCHANGE)),
                              ("strip", WORD, circular())):
        pairs = contacts(word, coords)
        data[key] = dict(word=word, points=coords, contacts=pairs)
    assert not data["basic"]["contacts"]
    assert data["exchange"]["contacts"] == [(0,5), (2,5), (2,7), (5,10)]
    full = data["strip"]["contacts"]
    assert len(full) == 34 and 500*len(full) >= 199*(4*16+2)
    assert [(i-2,j-2) for i,j in full if 2 <= i < j <= 14] == data["exchange"]["contacts"]
    return data


if __name__ == "__main__":
    data = examples()
    path = HOME/"figures/folds.json"
    raw = "{\n" + ",\n".join(f'  "{k}": {json.dumps(v)}' for k, v in data.items()) + "\n}\n"
    html = path.with_suffix(".html")
    head, tail = html.read_text().split('<script id="folds" type="application/json">\n')
    _, end = tail.split("</script>", 1)
    page = head + '<script id="folds" type="application/json">\n' + raw + "</script>" + end
    if sys.argv[1:] == ["--write"]:
        path.write_text(raw)
        html.write_text(page)
    assert path.read_text() == raw and html.read_text() == page
    print("Three simple cubic walks verified, scores 0, 4 and 34. "
          "Rule 101 at time 2, circular cut bound 30.")
