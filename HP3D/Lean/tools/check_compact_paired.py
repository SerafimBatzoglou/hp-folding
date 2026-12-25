"""Exact coefficient replay from Lean sources without packing or the generator."""
from ast import literal_eval
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
import re

from scan_ratio_checks import mul

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]/"HP3D"
MINIMA = [
    Q(743147734596053300448526107,4107587960937500000000000000000),
    Q(284381368508714465114839,1314428147500000000000000000),
    Q(20767138471182376821353791139,32860703687500000000000000000000),
]


def decode(src,count):
    vals = {}
    for l,k,b,x in re.findall(r"(?:\((\d+),|def streak := )Vector.signed (\d+) (\d+) (0x[0-9a-f]+)",src):
        base = 2**(int(k)+1)
        t = int(x,16)
        key = int(l or 8)
        assert key not in vals and t < base**count
        vals[key] = [((t >> (i*(int(k)+1))) % base)-int(b) for i in range(count)]
    return vals


def check(label,expected,*,family="Cubic",support="Paired",n=18,first=23,width=150,root=ROOT,bits=140):
    count = n*(n+1)//2
    data = (root/f"Compact{family}{label}.lean").read_text()
    costs = (ROOT/f"Compact{support}{label}.lean").read_text()
    forms = {int(i):literal_eval(s) for i,s in re.findall(r"def f(\d+) : Form := Merge.readVector (\[.*?\])",data)}
    prices = {int(i):forms[int(j)] for i,j in re.findall(r"  \| (\d+) => f(\d+)",data)}
    assert len(prices) == first+n+2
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
    graph = decode(costs,count)
    assert len(graph) == width
    front = literal_eval(definition("main").split(":=")[1].split(".contains")[0])
    grants = decode(definition("grants"),count)
    assert all(min(v)>=0 for v in grants.values())
    matrix = [(l,graph[l]) for l in front]+list(grants.items())
    assert len(rows("uses")) == count and len(front) == n+6
    rules = {}
    for label0,s in re.findall(r"  \| (\d+) => (\[.*?\])",definition("rule")):
        rules[int(label0)] = [(int(c),forms[int(i)],forms[int(j)]) for i,j,c in
            re.findall(r"\(\(f(\d+),f(\d+),fun _ => 1\),(-?\d+)\)",s)]
    assert rules.keys() == graph.keys()-set(front)
    factor = scaled("fee")*scaled("denom")
    for l,terms in rules.items():
        sums = defaultdict(int)
        for c,a,b in terms:
            for i,u in enumerate(a):
                for j,v in enumerate(b):
                    sums[min(i,j),max(i,j)] += c*u*v
        for r,i,j in rows("uses"):
            assert prices[i][i-first]==1 and sum(map(abs,prices[i]))==1
            assert prices[j][j-first]==1 and sum(map(abs,prices[j]))==1
            sums[i-first,j-first] -= graph[l][r]*factor
        assert len(sums) == count and not any(sums.values()), (l, min(sums.values()),max(sums.values()))
    print(label,"quadratics",len(rules),"all identities verified")
    def fees(tag, width):
        fields = frame(tag)
        for k,i,j in rows("uses"):
            last = [sum(fields[l][r]*c[k] for l,c in matrix) for r in range(width)]
            yield -scaled("fee"),prices[i],prices[j],last
    pure = poly("purePart")+list(fees("left",n))
    mixed = list(fees("right",7))
    for c,i,j,k in rows("deductions"):
        assert c >= 0
        pure.append((-c,prices[i],prices[j],prices[k]))
    for c,i,f in rows("squares"):
        assert c >= 0
        pure.append((-c,f,f,prices[i]))

    for table, arity in [(pure,n),(mixed,7)]:
        coeff = defaultdict(int)
        mag = 0
        for c,a,b,d in table:
            assert len(a) == len(b) == n and len(d) == arity
            mag += (6 if arity == n else 2)*abs(c)*max(map(abs,a))*max(map(abs,b))*max(map(abs,d))
            nz = [[(i,x) for i,x in enumerate(col) if x] for col in (a,b,d)]
            for (i,x),(j,y),(k,z) in product(*nz):
                key = (i,j,k if arity == n else k+n)
                coeff[tuple(sorted(key))] += c*x*y*z
        assert mag < 2**(bits if arity == n else 151)
        if arity == n:
            assert len(coeff) == count*(n+2)//3
            low = min(Q(x,scaled("scale")*mul(ids)) for ids,x in coeff.items())
            assert low == expected,(low,expected)
            # Decode the witness chunks and compare their sum to the full
            # polynomial expansion, including repeated indices.
            total = bound = 0
            for file in root.glob(f"Compact{family}{label}Block*.lean"):
                raw = file.read_text()
                digits = [int(v,16) for v in re.findall("0x[0-9a-f]+",raw)]
                assert max(digits) < 2**8192
                val = sum(d << (8192*i) for i,d in enumerate(digits))
                total += -val if "⟨-" in raw else val
                bound += int(raw.split(":ℤ),")[1].split("⟩")[0])
            assert bound == mag and total >= 0
            for ids,c in coeff.items():
                for i,j,k in permutations(ids):
                    lane = i+n*j+n*n*k
                    assert (total >> ((bits+1)*lane)) % 2**(bits+1) == c*6//mul(ids)
            print(label, "pure magnitude bits", mag.bit_length(), "minimum", low)
        else:
            assert not any(coeff.values())
            print(label, "mixed magnitude bits", mag.bit_length(), "all mixed terms cancel")


if __name__ == "__main__":
    for name, low in zip("ABC",MINIMA,strict=True):
        check(name,low)
