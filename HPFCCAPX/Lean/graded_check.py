"""Exact integer checks against the unrounded inequalities of the decoder."""
from math import isqrt


def compare(r, e):
    # Test all terms simultaneously at the endpoints of their allowed intervals.
    b, a, p = 2**r, 2, 2**(2*r)
    g = p + 143
    y = r**(2500+20*e)
    assert y <= b
    j = 4*g // y
    q = 216*r**4
    m = 2*(5000+11*q)
    radius = 10**8*q*m
    tips = 2*(m*(m+4)+4+2*m)+2
    u, t = r**(100+e), r**(600+5*e)
    assert 10**12*radius <= u and 100*u <= t
    h = 10*g*((3*q*p//2)*(m+1))
    witness = 200000*((j+isqrt(g))*q*p*m+g*m)
    deficit = witness+a*24*h//b
    dirty = deficit*(2*u+200*t+211)**3
    clean = 288*h*(24*u+13)*(2*u+1)**3//(t+1)
    sparse = h*12*tips//(2*(u//1000)+1)
    bad = (dirty+clean+sparse+20*g)*(4*radius+1)**3
    assert y*deficit <= r**14*g*p
    assert 6*r**(1+e)*bad <= g*p
    assert r**(1+e)*3*(bad*b+192*36*g*p) <= g*p*b
    # No tail restriction would allow the entire graph to be missed.
    assert r**(1+e)*200000*g*q*p*m > g*p


def levels(r, sizes):
    q = [1, r**2500][:len(sizes)]
    z = 2**(2*r) + sum(a*b for a, b in zip(q, sizes))
    m = [(z//(a*b)+1)*b for a, b in zip(q, sizes)]
    assert z <= sum(m) <= 4*z
    assert all(z <= a*b <= 2*z for a, b in zip(q, m))
    assert all(a*sum(m[i:]) <= 4*z for i, a in enumerate(q))
    assert all(sum(m) <= 4*a*b for a, b in zip(q, m))


if __name__ == "__main__":
    for e in (0, 1, 4):
        compare(65536, e)
    for r in (4096, 65536):
        for size in [(1,), (1, 1), (17, 3), (101, 147), (2**(2*r), 1)]:
            levels(r, size)
    print("3 full decoder comparisons and 10 integer copy schedules passed")
