"""Independently recompute the comparisons from cyclic strings and the emitted prices."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import re

from check_vertex_price import DIR, entries, observe, physical, vp

if not __debug__:
    raise RuntimeError("Enable assertions")


def rows(text,name,n,w):
    part = text.split("def "+name+" :",1)[1].split("  | _",1)[0]
    xs = re.findall(r"^  \| (\d+) => (0x\w+)",part,re.M)
    assert [int(i) for i,_ in xs] == list(range(n))
    return [[Q(a,10**12) for a in entries(x,w)] for _,x in xs]


def check(label,block):
    cap,n,t,_ = block
    data = (DIR/f"CompactVertex{label}Credit.lean").read_text()
    b = rows(data,"individual",66,100)
    c = rows(data,"pairs",n,15*n)
    lower = (DIR/f"CompactVertex{label}Price.lean").read_text()
    raw = re.findall(r"get (0x\w+)",lower)[1]
    loss = [Q(x,4*10**12) for x in entries(raw,66)]
    r = [observe(physical(w)) for _,w in vp.scan_cone.examples() if w != "0222"]
    for k,(vals,_) in enumerate(t["B"]):
        i,j = divmod(k,66)
        assert b[j][10*i:10*i+10] == list(vals)
    margins = []
    for (i,j),(head,_) in zip(combinations_with_replacement(range(n),2),t["F"],strict=True):
        v = c[i][15*j:15*(j+1)]
        assert v == list(head[n:])
        for d,w,g in zip(r,b,loss,strict=True):
            paid = Q(0)
            if j < 10:
                paid = w[10*i+j]+cap*g
                if i != j:
                    paid += w[10*j+i]+cap*g
            margins.append(paid-sum(x*y for x,y in zip(v,d,strict=True))/d[0])
    assert min(margins) >= 0
    print(label,"comparisons",len(margins),"minimum",min(margins))


if __name__ == "__main__":
    for key,data in zip("ACDEFG",vp.read().values(),strict=True):
        check(key,data)
