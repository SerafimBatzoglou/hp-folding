"""Independent replay of the circular pricing argument. Python 3.11+, stdlib.
The 94-bit edge records are used only to read the 10-bit successor index.
Recompute the four optimal transfers by enumerating matches on each block.
"""
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import re

HOME = Path(__file__).resolve().parent
ROOT = HOME.parent / "Lean/CubicHP/Frontiers"
if not __debug__:
    raise RuntimeError("Run without -O to enable every test")
TABLE = ((2,6,4,1),(3,7,5,8),(13,17,15,18))
FLIP = {4:6,6:4,5:7,7:5,15:17,17:15}
MASKS = {513:"Z",8200:"A",8204:"B",32800:"C",32816:"D",41004:"E",
         131200:"F",131204:"G",172204:"I",262400:"J",295200:"K",295216:"M",
         393664:"N",434684:"O",434687:"Q",435199:"*"}
SPECIAL = {1:"D R",2:"2 * R",3:"* A L R",4:"A S",5:"10 2 *",6:"10 F 1",
           7:"2 0 2 *",8:"A 10 A *"}
SIZES = ((1013,1001),(700,995),(40,126))
WEIGHTS = ((233,30,30),(216,30,27),(24,6,3))


def menu():
    gr, ed, price, tests = {}, {}, {}, {}
    seen = set()
    for line in (HOME/"menu.txt").read_text().splitlines():
        f = line.split()
        l,h,k = map(int,f[1:4] if f[0] != 'R' else f[2:5])
        assert l in (0,1) and h in (0,1) and (f[0],l,h,k) not in seen
        seen.add((f[0],l,h,k))
        if f[0] == 'T':
            w,*ms = map(int,f[4:])
            assert tests.setdefault(k,(w,ms)) == (w,ms)
            continue
        if f[0] == 'G':
            l,h,k,p,reg,*ms = map(int,f[1:])
            value = (reg,tuple(ms))
            assert gr.setdefault(k,value) == value
        else:
            assert f[0] == 'R'
            l,h,k,p,a,b,d,u,n,w,*cuts = map(int,f[2:])
            value = (f[1],a,b,d,u,n,w,tuple(cuts))
            assert ed.setdefault(k,value) == value
        assert price.setdefault(k,{}).setdefault(2*l+h,p) == p
    assert set(gr) == set(range(88,173))
    assert set(ed) == set(SPECIAL) | {k for k,(reg,_) in gr.items() if reg}
    assert len(ed) == 75 and ed.keys() == tests.keys()
    assert len(seen) == 4*(len(gr)+2*len(ed))
    codes = [0,1,2,3,4,5,6,7,8,10,13,15,17,18]
    alphabet = sum(1<<j for j in codes)
    literal = {s:m for m,s in MASKS.items()}
    literal.update({"S":3, "L":alphabet-3, "*":alphabet})
    for k,(_,a,b,d,u,n,w,cut) in ed.items():
        if k in SPECIAL:
            pattern = SPECIAL[k].split()
            assert w == int(pattern[-1] == "R")
            expect = [1<<int(s) if s.isdigit() else literal[s] for s in pattern if s != "R"]
        else:
            assert not w
            expect = [sum(1<<i for i in codes if m & (1<<(0 if i==10 else i)))
                      for m in gr[k][1]]
        assert tests[k] == (w,expect) and len(expect) == n
        assert a == 0 or (a == 1 and not cut)
        assert not d or (a == 0 and not u and expect[-1] == literal["N"])
        if k not in {*range(1,7),120,121,122,144,145,146}:
            assert n-len(cut) in (2,3) and n-len(cut)+u <= 3 and a == 0
    return gr,ed,{k:tuple(tab[i] for i in range(4)) for k,tab in price.items()}


def endpoints(ed, price):
    tau = F(921,10000)
    z,x = F(1,24),F(1,12)
    for k,(_,a,b,d,u,n,w,cut) in ed.items():
        assert 0 <= a < n and a not in cut and 0 < b <= 9
        assert not d or (n-1 != a and not w)
        assert len(set(cut)) == len(cut) and all(0 < i < n for i in cut)
        assert not (d or u) or n-1 not in cut
        for ins in range(u+1):
            delta = len(cut)-ins
            g = F(2*(b+d)-3*(len(cut)+ins),2)
            assert g >= tau*delta
            for high in range(2):
                sign = 1 if high else -1
                for l,ws in enumerate(((0,z),(z,x,tau))):
                    for t in ws:
                        weight = (F(1,24) if t <= x else
                                  (F(1,2)-t)/10 if high else (F(1,6)-t)/2)
                        assert g+sign*t*delta >= weight*price[k][2*l+high],k
    cap = F(193,500)
    gaps = [cap-u for u in (960*tau/233,48*(19*tau-z)/216,(3*tau-x)/(6*x))]
    assert min(gaps) == F(1,15000)
    assert F(3,2)+F(3,20)*(1-cap) == F(15921,10000)
    assert F(25000000,10000) >= 2427+2*F(199,500)
    print("75 physical edits, all price endpoints and final margins passed")


def suffixes(rules):
    return sorted({w[i:] for w,_ in rules for i in range(1,len(w))})


def reader(gr,price,table,rev):
    words = [(m[::-1] if rev else m,price[k][table]) for k,(_,m) in gr.items()]
    suffix = suffixes(words)

    def decode(raw):
        count = raw & 63
        raw >>= 6
        bag = []
        for _ in range(count):
            i,v = (raw & 255)-2,(raw >> 8)&255
            assert 0 <= i < len(suffix) and 0 < v < 128
            bag.append((suffix[i],v))
            raw >>= 16
        assert not raw and len(dict(bag)) == count
        return tuple(bag)

    @lru_cache(maxsize=14000)
    def block(pending,letters):
        if rev:
            letters = tuple(FLIP.get(c,c) for c in letters)
        # Scores on every whole tiling ending at the block boundary or
        # crossing it with a specified remaining suffix.
        states = {():0}
        for pos,c in enumerate(letters):
            nxt = {():states[()]}
            fresh = [(w,v+states[()]) for w,v in words]
            active = pending if not pos else [(w,v) for w,v in states.items() if w]
            for word,v in (*active,*fresh):
                if word[0] & (1<<c):
                    nxt[word[1:]] = max(v,nxt.get(word[1:],0))
            states = nxt
        return states

    def transfer(src,dst,letters):
        got = block(src,letters)
        # Skip a pending suffix if the carried-over value is unhelpful.
        g = got[()]
        return min([g]+[max(g,got.get(w,0))-v for w,v in dst])
    return decode,transfer


def read_certificate(key,count,decoders):
    deck, edges = [], {}
    for path in sorted(ROOT.glob(f"Proof{key}*.lean")):
        raw = path.read_text()
        for line in re.findall(r"\(card ([^)]*)\)",raw):
            f,d,*bags = [int(x,0) for x in line.split()]
            deck.append((f,d,tuple(fn(v) for fn,v in zip(decoders,bags,strict=True))))
        for i,rows in re.findall(r"theorem p\d+_(\d+) : Part [^\n]+\n  checked \[([^]]+)\]",raw):
            for j,v in enumerate(rows.split(','),int(i)):
                assert j not in edges
                edges[j] = int(v.strip(),16)
    assert len(deck) == len(edges) == count
    assert all(deck[i][0] == 2+i and not any(deck[i][2]) for i in (0,1))
    return deck,edges


def replay(band,first,gr,price):
    factor,lo,hi = WEIGHTS[band]
    size = SIZES[band][first]
    parity = [first,first,1-first,1-first]
    weights = [hi if h else lo for h in parity]
    dec, transfer = zip(*(reader(gr,price,2*(band != 0)+h,i%2) for i,h in enumerate(parity)))
    deck,edges = read_certificate(f"{band}{first}",size,dec)
    own = ((),(0,),(9,))
    for i,(flag,debt,src) in enumerate(deck):
        assert 0 <= flag < 4 and 0 <= debt <= 12*factor
        for rank in range(36):
            j = (edges[i] >> (94*rank)) & 1023
            f,d,dst = deck[j]
            a,e = divmod(rank//6,2)
            b,g = divmod(rank%6,2)
            assert f%2 == g and (b == 0 or f >= 2)
            left = own[a] + (TABLE[b][2*e+g],)
            right = (TABLE[a][2*(flag%2)+e],) + own[b]
            cost = (3,6,8 if a >= 1 and flag >= 2 else 6)[b]
            gains = [fn(p,q,u) for fn,p,q,u in zip(transfer,src,dst,(left,left,right,right))]
            assert debt + factor*cost <= d+sum(w*v for w,v in zip(weights,gains)),(band,first,i,rank)
    print(f"Graph {band}{first} passed, {size:,} states and {36*size:,} transitions")


def main():
    gr,ed,price = menu()
    endpoints(ed,price)
    for band in range(3):
        for first in range(2):
            replay(band,first,gr,price)


if __name__ == "__main__":
    main()
