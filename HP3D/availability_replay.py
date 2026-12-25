"""Replay AVAILABILITY with scalar tests on generators and independently derived prices."""
from functools import cache
from itertools import product
import json
from math import lcm
from pathlib import Path

from availability_gain import LINES
from positive_returns_checks import pay
from variable_slab_checks import reference

if not __debug__:
    raise RuntimeError('Enable assertions')

UNIT = lcm(131072*lcm(*range(1, 21)), 10**6)
CAP = 7800


def keys():
    path = Path(__file__).with_name('COMBINED_RUNS.md')
    values = [tuple(map(int, s.strip('|').split('|')[:-1]))
              for s in path.read_text().splitlines() if s.count('|') == 7 and s[1].isdigit()]
    assert len(values) == 12
    return values


KEYS = keys()


def masks(length, a):
    """First failure of a sequence of pair tests with a triple test on the first."""
    b = max(0, (4*a-3000)//3)
    yield 0, 0, (3000-a)*3000**(length-1)
    for n in range(1, length+1):
        rest = a**(n-1)
        if n < length:
            rest *= (3000-a)*3000**(length-n-1)
        yield n, 1, rest*b
        yield n, 0, rest*(a-b)


@cache
def payments(low, v, w):
    a = 3*low
    pairs = [(i, x, j, y, c*d) for i, x, c in masks(8, a)
             for j, y, d in masks(6, a) if c*d]
    assert sum(z[-1] for z in pairs) == 3000**14
    for k, pos, hh in product(range(1, 21), (0, 1), (0, 1)):
        total = sum(mass*pay(k, pos, hh, i, x, j, y) for i, x, j, y, mass in pairs)
        assert total*10**6 >= (v*k+w*hh)*3000**14
    gain = sum(mass for i, x, j, y, mass in pairs if i >= 2 or (i and j >= 3) or j >= 4)
    assert gain*10**6 >= 2*v*3000**14


@cache
def depth(key, m):
    if not m:
        return 0
    if m <= CAP:
        return reference(KEYS[key], m)[0]*(UNIT//131072)
    k, l, p, s, v = KEYS[key]
    penalty = 16*(l*l+s*s)+15*p*p+24*v*v
    price = (10*k-3)*65536-penalty
    return (m+1-2*k)*price*(UNIT//(k*131072))


def evaluate(row, target, m=0, g=0, r=0, streak=0):
    left, right, offers, charges = row
    active = int(m != 0)
    h = g+r+max(0, m-2)
    p, alpha, rho, mu, beta = target[:5]
    extra = target[5] if len(target) == 6 and m >= 4 else 0
    goal = (p*h-alpha*(g+r)+rho*r-mu*active+beta*streak-extra)*(UNIT//100000)
    n = (m+2)//3+int(m == 3)
    missing = min(3, n)
    nonnegative = [(1000-left)*n-1000*missing, 1000*missing-(1000-right)*n,
                   1000*(g-r), 1000*(r-active-streak), 1000*(active-streak)]
    balance = -sum(x*y for x, y in zip(nonnegative, charges, strict=True))*(UNIT//1000)
    for (name, *data), weight in offers:
        if name == 'skew':
            value = (543*(h-g)+270*r+15*(r-active)-208*streak)*(UNIT//128)
        elif name == 'steep':
            value = (744*h-138*g-145*r)*(UNIT//200)
        elif name == 'strip':
            gain = max([0]+[a*(m-1-k) for a, k in (
                (84, 143), (104, 151), (114, 159), (124, 166), (129, 173), (134, 189))])
            value = (720*h-75*g-112*r+gain)*(UNIT//200)
        elif name == 'variable':
            value = depth(data[0], m)
        else:
            assert name == 'six'
            u, v, rate, reward = data
            value = (rate*(g-active)+reward*streak)*(UNIT//10**6)
            if m:
                special = int(m == 3)
                cuts = 3*n-m-special
                cut_pairs = cuts-1+int(m < 5)
                twice_marks = 2*special-2+cuts
                twice_pairs = 2*special-1
                value += (27*n+2-16*cuts-22*special+2*cut_pairs
                          +2*twice_marks+twice_pairs)*(UNIT//2)
                value += ((4*u+v)*2*cuts+(4*v+u)*twice_marks)*(UNIT//128)
                value -= n*(2*u*u+u*v+2*v*v)*(UNIT//4096)
        balance += (value-goal)*weight
    return balance


def replay(prices_list=LINES, filename='availability_weights.txt'):
    src = Path(__file__).with_name(filename)
    lines = src.read_text().splitlines()
    checks = 0
    for j, target in enumerate(prices_list):
        assert len(target) in (5, 6)
        end = 0
        for _ in range(27):
            a, b, offers, fees = row = json.loads(lines.pop(0))
            assert a == end and a < b <= 1000 and len(fees) == 5 and min(fees) >= 0
            end = b
            assert offers and min(w for _, w in offers) > 0
            for (tag, *args), w in offers:
                if tag == 'six':
                    assert min(args) >= 0
                    payments(a, *args[2:])
            for g, r, f in ((1, 0, 0), (0, 1, 0), (0, 1, 1)):
                assert evaluate(row, target, g=g, r=r, streak=f) > 0
            worst = min(evaluate(row, target, m) for m in range(3, CAP+1))
            assert worst > 0
            checks += CAP-2
            for m in range(CAP+1, CAP+4):
                assert 0 < evaluate(row, target, m) < evaluate(row, target, m+3)
        assert end == 1000
        print('Line', j+1, 'passed', flush=True)
    assert not lines
    print('Run tests and price pairs', checks, payments.cache_info().currsize, flush=True)


if __name__ == '__main__':
    replay()
