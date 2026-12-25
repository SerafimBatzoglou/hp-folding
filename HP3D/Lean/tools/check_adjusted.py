"""Independent rational interpolation of the six adjusted offer-32 corners."""
import re
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod

from check_compact_ten import ROOT, solve

if not __debug__:
    raise RuntimeError("Enable assertions")


def value(x, g, r, v, left, right):
    mu = g+v
    target = (Q(15, 4)-Q(3, 8)*g-Q(9, 16)*(r+x+v)
              +Q(3, 23504)*(12*g+69*r-57*(x+v))+Q(1, 100000))
    base = Q(7, 2)+g-target
    test = Q(14, 5)*(Q(51, 1000)-x)-Q(1, 100000)-Q(3, 23504)*(12*g+69*r-57*(x+v))
    forms = [Q(1), x, 2*r-v, g-r-x, v-Q(1, 20), base-Q(76, 1000000)-Q(777, 1000)*(x+v),
             Q(1, 8)-v, test]
    n, m = x*(left > 0), x*(right > 0)
    u, w = x*(left == 2), x*(right == 2)
    gap = base-mu*(9*x-n-m+u+w)+(mu-r)*(n*m+u*w)
    for i, j, a, b in [(n, m, u, w), (m, n, w, u)]:
        gap += Q(9, 4)*(x-i)*(mu-r+(1-mu)*b)
        gap += ((1-mu)*(j+b)-r*j)*(Q(153, 50)*i+a)
    penalty = ((3*x-2*(n+m))**2+2*(2*n-m)*(2*m-n))/3
    return forms, gap-Q(17, 25)*penalty


def main():
    src = (ROOT/"CompactAdjustedPrices.lean").read_text()
    blocks = src.split("· linarith only [")[1:]
    for pair, block in zip(combinations_with_replacement(range(3), 2), blocks, strict=True):
        support = [[int(k) for k in re.findall("a([1-7])", item)]
                   for item in block.split("]")[0].split(",")]
        assert all(1 <= len(s) <= 3 for s in support)
        table = []
        for point in combinations_with_replacement(range(5), 3):
            args = [Q(point.count(i)) for i in range(1, 5)]
            f, gap = value(*args, *pair)
            table.append([Q(1)]+[prod(f[i] for i in s) for s in support]+[gap])
        weights = solve(table)
        assert min(weights) >= 0 and weights[0] > Q(1, 10000)
        print(pair, len(weights)-1, "products, constant", weights[0])


if __name__ == "__main__":
    main()
