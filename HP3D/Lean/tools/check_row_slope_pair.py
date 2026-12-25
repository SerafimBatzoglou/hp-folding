"""Independently expand the physical linear and pair terms and decode each receipt."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import re
from ast import literal_eval

from check_row_matrix import DIR, direct, clean, var, Poly, rebuild, deviations, alg


def extract(band,n):
    total,_ = rebuild(band,([([0]*10,[]) for _ in range(55)],[]))
    v = deviations()
    D = {p:Poly() for p in combinations_with_replacement(range(n),2)}
    L = [[Poly() for _ in range(15)] for _ in range(10)]
    for (i,j,k),a in total.items():
        if k >= 10 and j < 10:
            D[i,j] += a*(v[k-10] if k < 25 else var(k-25))
        elif k >= 25 and i < 10:
            L[i][j-10] += a*var(k-25)
    if n == 11:
        for i in range(10):
            avg = Q(1,2)*(L[i][3]+L[i][4])
            D[i,10] = Q(1,10)*avg
            for j in [3,4]:
                L[i][j] -= avg
    return L,D


def verify(key,band,table):
    _,n,_,_ = table
    L,D = extract(band,n)
    def text(label):
        return (DIR/f"CompactVertex{key}{label}.lean").read_text()
    q = {int(i):direct(xs) for i,xs in re.findall(r"^  \| (\d+) => (\[.*\])$",text("Domain"),re.M)}
    for family,label in [("Slope","B"),("Pair","F")]:
        src = text(family)
        rows = {(int(i),int(j)):direct(xs) for i,j,xs in re.findall(
            r"^  \| (\d+),(\d+) => (\[.*\])",src,re.M)}
        receipts = re.findall(r"^  \| (\d+),(\d+) => ⟨(\d+),(\d+),(\[.*\])⟩",src,re.M)
        mass = int(re.search(r"def weight : ℕ := (\d+)",text("Masses"))[1])
        scale = int(re.search(r"def factor : ℕ := (\d+)",src)[1])*10**12*mass
        if label == "F":
            scale *= int(re.search(r"def scale : ℕ := (\d+)",text("Cube"))[1])
        needed = product(range(10),range(15)) if label == "B" else D
        for i,j in needed:
            expected = L[i][j] if label == "B" else D[i,j]
            assert clean(rows.get((i,j),Poly())) == clean(scale*expected)
        packed = text(label)
        den = int(re.search(r"def scale : ℕ := (\d+)",packed)[1])
        indices = product(range(10),range(66)) if label == "B" else D
        from vertex_prices_checks import cycle,observe
        rays = [observe(cycle(w)) for _,w in alg.scan_cone.examples() if w != "0222"]
        for (i,j),(u,v,row,rate,extra),(_,terms) in zip(indices,receipts,table[2][label],strict=True):
            assert (i,j)==(int(u),int(v))
            a = rays[j][0] if label=="B" else 1
            assert den*int(rate) == scale*a
            assert {k:Q(w*1762800000,scale*a) for w,k in literal_eval(extra)} == dict(terms)
            assert int(row) == (i*66+j if label=="B" else list(D).index((i,j)))
            assert all(k in q for k,_ in terms)
        print(key,family,"linear forms",len(rows),"receipts",len(receipts))


if __name__ == "__main__":
    for key,(band,case) in zip("ACDEFG",alg.read().items(),strict=True):
        if key in "ACDEFG":
            verify(key,band,case)
