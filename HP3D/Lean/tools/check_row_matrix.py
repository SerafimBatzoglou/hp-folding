"""Check the high matrix against the physical cubic expansion and all its tickets."""
from ast import literal_eval
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import re

from check_compact_outer import DIR
from check_vertex_price import entries
from vertex_prices_checks import rebuild, var, Poly, deviations, alg

if not __debug__:
    raise RuntimeError("Enable assertions")


def physical(band,cap):
    # Independent derivation from original contact products.
    total,limits = rebuild(band,([([0]*10,[]) for _ in range(55)],[]))
    E = [sum((-v*var(i-25) for (i,),v in l.items()),Poly()) for l in limits]
    E[37] = cap*var(0)-var(4)
    h,x,g = map(var,range(3))
    d = deviations()
    M = var(3)-Q(1,2)*(d[1]+d[2])
    b = band[1]
    m = [(var(k)+var(286+k))*Q(1,2) for k in (29,52,71,187,199,203)]
    p = [h-(1/b)*g,(1/b)*M,(1/b)*(g-x-M-m[0])]
    p.extend((j+2)/b*(u-v) for j,(u,v) in enumerate(zip(m[:5],m[1:],strict=True)))
    p += [(7/b)*m[-1], (1/b)*(x-sum(m,Poly()))]
    K = [[Poly() for _ in d] for _ in d]
    for (i,j,k),w in total.items():
        if 10 <= j <= k < 25:
            K[j-10][k-10] += w*(p+d)[i]
        elif 10 <= i <= j < 25 <= k:
            K[i-10][j-10] += w*var(k-25)
    return E,K


def direct(l):
    return sum((w*var(i) for w,i in literal_eval(l)),Poly())


def clean(p):
    return {k:a for k,a in p.items() if a}


def verify(key,band,case):
    E,K = physical(band,case[0])
    def text(label):
        return (DIR/f"CompactVertex{key}{label}.lean").read_text()
    src = text("Matrix")
    den = int(re.search(r"def denom : ℕ := (\d+)",src)[1])
    full = den*10**12
    H = {(int(i),int(j)):direct(xs) for i,j,xs in
         re.findall(r"^  \| (\d+),(\d+) => (\[.*\])$",src,re.M)}
    for i,j in product(range(15),repeat=2):
        assert clean(H.get((i,j),Poly())) == clean(full*K[i][j])
    q = {int(i):direct(xs) for i,xs in re.findall(r"^  \| (\d+) => (\[.*\])$",text("Domain"),re.M)}
    assert set(q) == set(range(41))
    for i,form in q.items():
        assert clean(form) == clean(1762800000*E[i]), i
    data = text("G")
    k = int(re.search(r"Vector.Lane.fast (\d+) 231",data)[1])
    cols = {int(i):int(x,16) for i,x in re.findall(r"\((\d+),(0x\w+)\)",data)}
    cols[8] = int(re.search(r"def streak := (0x\w+)",data)[1],16)
    grid = entries(re.findall(r"get (0x\w+)",text("Price"))[0],441)
    tickets = re.findall(r"^  \| (\d+),(\d+) => ⟨(\d+),(\d+),(\[.*\])⟩",src,re.M)
    for (i,j),(u,v,row,rate,extra) in zip(combinations_with_replacement(range(21),2),tickets,strict=True):
        assert (i,j) == (int(u),int(v))
        r = int(row)
        assert 0 <= r < 231
        a,b = i-6*(i>=15),j-6*(j>=15)
        sign = -1 if i < 15 <= j else 1
        expect = sign*(H.get((a,b),Poly())+H.get((b,a),Poly()))-2*den*grid[21*i+j]*var(0)
        for w,n in literal_eval(extra):
            assert w >= 0
            expect -= w*q[n]
        coeff = { (l,):int(rate)*(((x >> ((k+1)*r)) % (1 << (k-10)))-(1 << (k-11)))
                  for l,x in cols.items() }
        assert clean(expect) == clean(coeff)
    print(key,"affine",len(q),"high forms",len(H),"graph identities",len(tickets))


if __name__ == "__main__":
    for label,(band,case) in zip("ACDEFG",alg.read().items(),strict=True):
        if label in "ACDEFG":
            verify(label,band,case)
