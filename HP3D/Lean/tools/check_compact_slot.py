"""Exact coefficient replay from Lean sources without packing or the generator."""
from ast import literal_eval
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re

from scan_ratio_checks import mul

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]/"HP3D"
MINIMA = [
    Q(206975633911153063,72171970000000000000),
    Q(11320954987496587,36085985000000000000),
    Q(28930578848456677557,72171970000000000000000),
]


def check(label, expected):
    data = (ROOT/f"CompactInterval{label}.lean").read_text()
    costs = (ROOT/f"CompactSlot{label}.lean").read_text()
    forms = {int(i):literal_eval(s) for i,s in re.findall(r"def f(\d+) : Form := Merge.readVector (\[.*?\])",data)}
    prices = {int(i):forms[int(j)] for i,j in re.findall(r"  \| (\d+) => f(\d+)",data)}
    assert len(prices) == 33
    def definition(tag):
        return data.split(f"def {tag} ")[1].split("\n\ndef ")[0]
    def rows(tag):
        return literal_eval(definition(tag).split(":=")[1].strip().replace("Merge.readVector ",""))
    def frame(tag):
        return {int(i):literal_eval(raw) for i,raw in
                re.findall(r"  \| (\d+) => Merge.readVector (\[.*?\])",definition(tag))}
    def poly(tag):
        return [(int(k),forms[int(i)],forms[int(j)],forms[int(l)]) for i,j,l,k in
                re.findall(r"\(\(f(\d+),f(\d+),f(\d+)\),(-?\d+)\)",definition(tag))]
    def scaled(tag):
        return int(definition(tag).split(":=")[1].splitlines()[0])
    matrix = [(int(i),literal_eval(raw)) for i,raw in re.findall(r"\((\d+),Merge.readVector (\[.*?\])\)",costs)]
    assert all(min(col) >= 0 for _,col in rows("grants"))
    matrix += rows("grants")
    assert len(rows("uses")) == 78
    def fees(tag, width):
        fields = frame(tag)
        for k,i,j in rows("uses"):
            last = [sum(fields[l][r]*c[k] for l,c in matrix) for r in range(width)]
            yield -scaled("fee"),prices[i],prices[j],last
    pure = poly("purePart")+list(fees("left",12))
    mixed = poly("mixedPart")+list(fees("right",17))
    for c,i,j,k in rows("deductions"):
        assert c >= 0
        pure.append((-c,prices[i],prices[j],prices[k]))
    for c,i,f in rows("squares"):
        assert c >= 0
        pure.append((-c,f,f,prices[i]))

    for table, arity in [(pure,12),(mixed,17)]:
        coeff = defaultdict(int)
        mag = 0
        for c,a,b,d in table:
            assert len(a) == len(b) == 12 and len(d) == arity
            mag += (6 if arity == 12 else 2)*abs(c)*max(map(abs,a))*max(map(abs,b))*max(map(abs,d))
            nz = [[(i,x) for i,x in enumerate(col) if x] for col in (a,b,d)]
            for (i,x),(j,y),(k,z) in product(*nz):
                key = (i,j,k if arity == 12 else k+12)
                coeff[tuple(sorted(key))] += c*x*y*z
        assert mag < 2**135
        if arity == 12:
            assert len(coeff) == 364
            low = min(Q(x,scaled("scale")*mul(ids)) for ids,x in coeff.items())
            assert low == expected
            print(label, "pure magnitude bits", mag.bit_length(), "minimum", low)
        else:
            assert not any(coeff.values())
            print(label, "mixed magnitude bits", mag.bit_length(), "all mixed terms cancel")


if __name__ == "__main__":
    for name, low in zip("ABC",MINIMA,strict=True):
        check(name,low)
