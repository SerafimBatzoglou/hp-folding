"""Rebuild the eight larger-match cubics independently from the projected original score."""
from ast import literal_eval
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers
from math import prod
from pathlib import Path
import re

from vertex_prices_checks import rebuild, var, combine, Poly, mul
from group_prices_checks import forms as physical_forms
import group_prices as group
import isolated_prices as isolated
import upper_prices as upper
import loss_prices as loss

if not __debug__:
    raise RuntimeError("Enable assertions")

DIR = Path(__file__).resolve().parents[1]/"HP3D"


def decode(tag,key,case):
    band=key[0]
    prices,deductions=case
    n=len(prices[0][0])-15
    filename = DIR/f"CompactFull{tag}Cube.lean"
    text = filename.read_text()
    scale = int(re.search(r"def scale : ℕ := (\d+)",text)[1])
    q = [var(j) for j in range(n)]
    def read(xs):
        v = literal_eval(xs)
        assert len(v) == n
        return combine(v,q)
    def clean(p):
        return {i:a for i,a in p.items() if a}
    y,projected = physical_forms(q,key,2 if tag.startswith("D") else 0)
    total,_ = rebuild(band,([([0]*10,[]) for _ in range(55)],[]))
    ref=(DIR/f"CompactVertex{tag[0]}Cube.lean").read_text()
    m=int(re.search(r"enlarge (\d+) atoms",text)[1])
    assert scale==m*int(re.search(r"def scale : ℕ := (\d+)",ref)[1])
    raw = re.findall(r"\(\(Scan.unit (\d+),Scan.unit (\d+),Scan.unit (\d+)\),(-?\d+)\)",ref)
    poly = Poly()
    for i,j,k,c in raw:
        poly += Q(m*int(c),scale)*q[int(i)]*q[int(j)]*q[int(k)]
    expected = {ids:a for ids,a in total.items() if max(ids)<10 and a}
    assert clean(poly) == expected
    rows = re.findall(r"^  \| (\d+),(\d+) => Merge.readVector (\[.*\])$",text,re.M)
    for (i,j),(u,v,vec),(head,_) in zip(powers(range(n),2),rows,prices,strict=True):
        assert (int(u),int(v)) == (i,j)
        value = Q(1,scale)*read(vec)
        assert clean(value) == clean(combine(head[:n],y))
        poly += value*q[i]*q[j]
    forms = []
    factors = []
    for i,vec in re.findall(r"^  \| (\d+) => Merge.readVector (\[.*\])$",text,re.M):
        assert int(i) == len(forms)
        f = read(vec)
        original = projected[int(i)]
        k = next(iter(clean(original)))
        ratio = Q(f[k])/Q(original[k])
        assert ratio > 0 and clean(f) == clean(ratio*original)
        factors.append(ratio)
        forms.append(f)
    assert len(forms) == len(projected)
    products = iter(re.findall(r"^  \((\d+),(\d+),(\d+),(\d+)\)",text,re.M))
    squares = iter(re.findall(r"^  \((\d+),(\d+),Merge.readVector (\[.*\])\)",text,re.M))
    for a,w,ids in deductions:
        if len(ids) == 2:
            t,k,i,j = map(int,next(products))
            assert (i,j) == tuple(ids)
            value = forms[i]*forms[j]
            factor = factors[i]*factors[j]
        else:
            x,z,row = next(squares)
            t,k = int(x),int(z)
            assert tuple(literal_eval(row)) == tuple(ids)
            value = read(row)**2
            factor = 1
        assert a == k and Q(t,scale)*factors[k]*factor == w, (a,k,w,Q(t,scale)*factors[k]*factor)
        poly -= Q(t,scale)*forms[k]*value
    assert next(products,None) is next(squares,None) is None
    low = min(poly.get(ijk,0)*Q(1,mul(ijk)) for ijk in powers(range(n),3))
    assert low > 0
    print(tag,n**3,"ordered terms",len(expected),"base coefficients",len(deductions),"deductions",low)


if __name__ == "__main__":
    tables=group.read()
    tables.update(loss.read()[1])
    for _,entries in [*isolated.read().values(),*upper.read().values()]:
        tables.update(entries)
    assert len(tables)==8
    for tag,(key,case) in zip(["A0","A1","C","D0","D1","E","F","G"],sorted(tables.items()),strict=True):
        if tag in ["A0","A1","C","D0","D1","E","F","G"]:
            decode(tag,key,case)
