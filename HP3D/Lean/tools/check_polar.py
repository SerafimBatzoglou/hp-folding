"""Replay the sheet comparison with plain integer coefficients on sorted
triples. No polarization, packed digits or generator imports. Also re-evaluate
the full sheet on physical flows using the original product charges."""
from ast import literal_eval
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import re

import six_payment_checks as raw
from zero_match import BANDS

if not __debug__:
    raise RuntimeError("Enable assertions")

DIR=Path(__file__).resolve().parents[1]/"HP3D"


def collect(rows):
    results=defaultdict(int)
    for w,a,b,c in rows:
        for (x,i),(y,j),(z,k) in product(a,b,c):
            results[tuple(sorted([i,j,k]))]+=w*x*y*z
    return {k:v for k,v in results.items() if v}


def test(key,band,extra):
    def source(name):
        return (DIR/f"CompactVertex{key}{name}.lean").read_text()
    def constant(name,item):
        return int(re.search(fr"def {item} : ℕ := (\d+)",source(name))[1])
    def read(s):
        return {int(i):literal_eval(f) for i,f in re.findall(r"^  \| (\d+) => (\[.*\])$",s,re.M)}
    def ratio(n):
        assert common%n==0
        return common//n
    common=constant("Difference","common")
    scale=constant("Sheet","rawScale")
    weight=constant("Masses","weight")
    cube=constant("Cube","scale")
    v=read((DIR/"CompactScanProject.lean").read_text().split("def terms :")[1].split("| _ =>")[0])
    p=read(source("Masses"))
    assert len(p)==(11 if key=="A" else 10) and len(v)==22
    sheet=[(int(w)*ratio(scale),literal_eval(a),literal_eval(b),literal_eval(c))
           for w,a,b,c in re.findall(r"^  ⟨(-?\d+),(\[.*?\]),(\[.*?\]),(\[.*?\])⟩",source("Sheet"),re.M)]
    entries=re.findall(r"\(\(Scan.unit (\d+),Scan.unit (\d+),Scan.unit (\d+)\),(-?\d+)\)",source("Cube"))
    result=[(int(w)*ratio(weight**3*cube),p[int(i)],p[int(j)],p[int(k)]) for i,j,k,w in entries]
    for family,m,left,right in [("Pair",weight**3*cube,p,p),("Slope",weight**2,p,v),("Matrix",1,v,v)]:
        n=m*10**12*constant(family,"denom" if family=="Matrix" else "factor")
        for i,j,l in re.findall(r"^  \| (\d+),(\d+) => (\[.*\])$",source(family),re.M):
            result.append((ratio(n),left[int(i)],right[int(j)],literal_eval(l)))
    expected=collect(sheet)
    assert expected and collect(result)==expected
    # Sensitivity to sign, scale and column corruption on a nonzero entry.
    w,a,b,c=result[-1]
    for t in [(-w,a,b,c),(w+1,a,b,c),(w,a,b,[(x,i+1) for x,i in c])]:
        assert collect([t])!=collect([result[-1]])
    path=raw.six.joint.FILE.with_name("joint_clearance_cases.txt")
    row=path.read_text().splitlines()[raw.six.joint.BANDS.index(band)].split()
    base=raw.joint.counts({k:int(x) for k,x in zip(row[::2],row[1::2],strict=True)})
    for word in ["","0122222221","0000012211200120112","212222211112100100110"]:
        z=base
        if word:
            z=[a+b for a,b in zip(base,raw.joint.counts({word:1}),strict=True)]
        val=sum(w*prod(z[i] for i in ids) for ids,w in expected.items())
        assert Q(val,common*z[0]**3)==raw.direct(z,band,extra)
    print(key,"sheet products",len(sheet),"price products",len(result),
          "nonzero coefficients",len(expected),"flows",4)


if __name__=="__main__":
    extra=raw.selection()[1]
    for key,band in zip("ACDEFG",BANDS,strict=True):
        if key in "ACDEFG":
            test(key,band,extra)
