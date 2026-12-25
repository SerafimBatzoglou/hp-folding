"""Check direction, acceptance, coordinates and binary score using occupied lattice sites."""
from collections import Counter
from itertools import product
import sys
from check_matching import unpair


def require(p, msg):
    if not p:
        raise ValueError(msg)


def reconstruct(s, y):
    if len(y) != 3*max(0, len(s)-1):
        return "width", []
    points = [(0, 0, 0)] if s else []
    for i in range(0, len(y), 3):
        axis = {"00": 0, "01": 1, "10": 2}.get(y[i:i+2])
        if axis is None:
            return "axis", []
        q = list(points[-1])
        q[axis] += -1 if y[i+2] == "1" else 1
        points.append(tuple(q))
    if len(set(points)) != len(s):
        return "collision", []
    return "ok", points


def score(s, points):
    # Count every occupied positive-axis H-H edge and remove the chain bonds.
    occupied = {v for bit, v in zip(s, points) if bit == "1"}
    edges = 0
    for v in occupied:
        for axis in range(3):
            w = list(v)
            w[axis] += 1
            edges += tuple(w) in occupied
    return edges - sum(a == b == "1" for a, b in zip(s, s[1:]))


def check_row(row):
    pair, syntax, valid, tag, *suffix = row.split()
    require(not (set(pair) - {"0", "1"}), "nonbinary input")
    s, y = unpair(pair)
    status, pts = reconstruct(s, y)
    require((syntax == "true") == (status in {"ok", "collision"}) and
            syntax in {"true", "false"}, "wrong direction parser")
    require(valid == str(status == "ok").lower(), "wrong validity bit")
    if status != "ok":
        require(tag == "reject" and not suffix, "incorrectly accepted")
        return len(s), y, status, 0, False
    require(tag == "ok" and len(suffix) == 1+len(s), "wrong coordinate count")
    require([tuple(map(int, q.split(","))) for q in suffix[1:]] == pts, "wrong prefix sums")
    v = score(s, pts)
    require(suffix[0] == (bin(v)[2:][::-1] if v else "-"), "wrong binary score")
    cube = False
    if len(s) > 6 and "0" not in s:
        n = {8: 2, 27: 3, 64: 4}[len(s)]
        axes = [range(min(t), min(t)+n) for t in zip(*pts)]
        cube = set(product(*axes)) == set(pts)
        if cube:
            require(v == 3*n*n*(n-1) - (n**3-1), "closed form for filled cubes")
        else:
            # Flipping the final step exits the 2-cube without colliding.
            require(n == 2 and abs(pts[-1][0]) == 2 and v == 3, "wrong final-step perturbation")
    return len(s), y, status, v, cube


def check(records):
    totals = Counter()
    cases = Counter()
    coords = cubes = largest = 0
    for i, row in enumerate(records):
        n, y, status, value, cube = check_row(row)
        if i >= len(records)-24:
            side, test = divmod(i-(len(records)-24), 8)
            outcome = ("ok", "ok", "collision" if side else "ok", "axis")[test % 4]
            require((n, status, cube) == ((side+2)**3, outcome, test % 4 == 0), "long-case coverage")
        cases[n, y] += 1
        totals[status] += 1
        if status == "ok":
            coords += n
            cubes += cube
            largest = max(largest, value)
    for n in range(7):
        for width in set(range(9)) | {3*max(0, n-1)}:
            for bits in product("01", repeat=width):
                require(cases[n, "".join(bits)] == 1, "missing or repeated short candidate")
    require(len(records) == 40977 and cubes == 6 and largest == 81, "incomplete coverage")
    print(f"{len(records)} candidates, {totals['ok']} valid, {totals['width']} wrong length, "
          f"{totals['axis']} illegal direction, {totals['collision']} collision, "
          f"{coords} coordinates, {cubes} all-H cubes, max score {largest}")


if __name__ == "__main__":
    records = list(sys.stdin)
    check(records)
    valid, invalid = records[-4].split(), records[-2].split()
    for original, index, replacement in ((invalid, 2, "true"), (invalid, 1, "false"),
                                         (valid, 4, "1010"), (valid, 5, "0,0,-1"),
                                         (valid, -1, "0,0,0"), (valid, 3, "reject")):
        row = original.copy()
        row[index] = replacement
        try:
            check_row(" ".join(row))
        except ValueError:
            continue
        raise ValueError(("undetected corruption", index))
    print("6 deliberate corruptions detected")
