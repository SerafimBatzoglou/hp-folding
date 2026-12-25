"""Test the block identities, overflow budget and resulting scalar certificate."""

from collections import Counter
from itertools import product
from random import Random
from marked import product_bound, periodic, credit, gaps, inventory
from sparse import ceiling


def polynomial(m, d, p, q):
    s, e = p + q, d + q - p
    return (4*m*m - 12*m*s + 3*s*s - 104*m + 36*s - 36
            + (16*m - 6*s - 52)*d + 3*d*d + 4*e*e)


def interpolation():
    # Direct polynomial comparison over three values of each variable.
    for m, d, p, q in product(range(3), repeat=4):
        a = m + d
        s, e, h = p + q, d + q - p, a + m
        length = h - s
        value = (24*a*m - (12*m+16)*h - 36*length - 36 + length**2
                 - 8*m*s + 2*(s-d)**2 + 4*e**2)
        assert value == polynomial(m, d, p, q)


def audit(w, c):
    circle, xs, ys = inventory(w)
    a, m = len(xs), len(ys)
    if not m:
        return
    h, d = a + m, a - m
    singleton = {i for i, t in enumerate(w) if t == "H"
                 and (i == 0 or w[i-1] == "P") and (i+1 == len(w) or w[i+1] == "P")}
    p, q = (len(singleton.intersection(arm)) for arm in (xs, ys))
    s = len(singleton)
    blocks = [b for b in w.split("P") if len(b) >= 2]
    b = len(blocks)
    x, y = gaps(circle, xs, 1), gaps(circle, ys, -1)
    X, Y = Counter(x), Counter(y)
    tx, ty = X[5], Y[5]
    assert (tx, ty) == (a - b - p, m - b - q)
    e = tx - ty
    u = sum(len(z) - 1 for z in blocks)
    assert abs(e) <= b and u == tx + ty + b
    assert X[0] + X[4] == d + q + X[3]
    assert Y[0] + Y[4] == p - d + Y[3]
    r, t = sum(periodic(x)), sum(periodic(y))
    assert r <= min(p, X[0]) and t <= min(q, Y[0])
    D = r*m + t*a - r*t
    K = sum(v * w * credit(i, j) for i, v in X.items() for j, w in Y.items())
    I = sum(w[i:i + 2] == "HH" for i in xs)
    J = u - I
    assert K == (2*(I-tx)*(I-ty) + 2*(J-tx)*(J-ty)
                 + tx*ty + 2*tx*Y[3] + 2*ty*X[3])
    assert 2*tx*Y[3]+2*ty*X[3]+p*m+q*a-p*q-D >= 2*e**2
    assert K-D >= b*b+e*e+tx*ty - (m*p+a*q-p*q)
    test = polynomial(m, d, p, q)
    assert 8*(3*a*m+K-D-6*u) - (12*m+16)*h >= test
    c["words"] += 1
    c["overflow"] += D > 0
    c["nonzero imbalance"] += e != 0
    c["singleton present"] += s > 0
    if test > 0:
        c["certificate"] += 1
        assert 8*product_bound(w) >= 3*ceiling(w)
    if m >= 17 and (3*(s+10)-6*m <= 0 and (6*m-3*(s+10))**2 >= 24*m*m):
        c["uniform"] += 1
        assert test > 0
    if m >= 277 and 3*s <= m:
        assert test > 0


def main():
    interpolation()
    c = Counter()
    for n in range(1, 15):
        for s in product("HP", repeat=n):
            audit("".join(s), c)
    print(c, flush=True)
    rng = Random(45196)
    for _ in range(3000):
        blocks = ["H"*rng.choice([1, 1, 2, 2, 3, 4, 5, 8]) + "P"*rng.randint(1, 7)
                  for _ in range(rng.randint(10, 190))]
        audit("".join(blocks), c)
    for m in [17, 35, 82, 168, 277, 309, 600, 4000]:
        for i in range(3):
            # Balance both colors but vary the positions of singleton blocks.
            k = m//6
            blocks = ["HPP"]*(2*k) + ["HHHHPP"]*((m-k)//2) + ["HHPP"]*((m-k)%2)
            if i:
                rng.shuffle(blocks)
            audit("".join(blocks), c)
    print(c)


if __name__ == "__main__":
    main()
