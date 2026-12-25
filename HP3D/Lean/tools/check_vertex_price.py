"""Recover every integer in the signed price table and test using cyclic strings."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
import re

from reservation_bound_checks import physical
from scan_cone_checks import observe
import vertex_prices as vp

if not __debug__:
    raise RuntimeError("Enable assertions")

DIR = Path(__file__).resolve().parents[1]/"HP3D"


def entries(x,n):
    z = int(x,16)
    a = []
    for _ in range(n):
        z,t = divmod(z,2**59)
        a.append(t-2**58)
    assert not z
    return a


def check(label,t):
    src = (DIR/f"CompactVertex{label}Price.lean").read_text()
    x,y = re.findall(r"get (0x[\da-f]+)",src)
    grid = [Q(n,10**12) for n in entries(x,441)]
    loss = [Q(n,4*10**12) for n in entries(y,66)]
    for (i,j),((v,),_) in zip(combinations_with_replacement(range(21),2),t[2]["G"],strict=True):
        assert grid[21*i+j] == grid[21*j+i] == v
    rays = []
    for _,w in vp.scan_cone.examples():
        if w == "0222":
            continue
        r = observe(physical(w))
        rays.append([(i+6*(u<0),Q(abs(u),r[0])) for i,u in enumerate(r) if u])
    assert len(rays) == 66
    def dot(s,t):
        return sum(a*b*grid[21*i+j] for (i,a),(j,b) in product(s,t))
    for v,s in zip(loss,rays,strict=True):
        assert v == min([Q(0)]+[dot(s,t) for t in rays])
    print(label, "entries",len(grid),"ordered pairs",len(rays)**2,"minimum",min(loss))


if __name__ == "__main__":
    for label,block in zip("ACDEFG",vp.read().values(),strict=True):
        check(label,block)
