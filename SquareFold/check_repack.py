"""S84 forward finite induction. Balances count half contacts."""
from itertools import product
from check_swing import moves, add

LABELS = dict(L=(4,), Z=(2,), S=(4,2), T=(2,2), D=(4,4), R=(2,4))


def letters(turn):
    for p,q in product("LSD" if turn else "LZSTDR",repeat=2):
        if p in "LZ" or q in "LZ":
            if p not in "ST" and q not in "ST":
                continue
            w = 3
        else:
            if "D" in p+q and (p in "RT" or q in "RT"):
                continue
            w = 6
        yield LABELS[p], LABELS[q], w


def step(row,a,b,start,w):
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):2-w}
        if b:
            tab.update({(f,a,()):4-w for f in (2*int(b[0]==2),4)})
        if a:
            tab.update({(f,(),b):4-w for f in (int(a[0]==2),5)})
    elif start:
        tab = {}
        for (f,x,y),v in row.items():
            if (x and x[0]%2) or (y and y[0]%2):
                continue
            add(tab,(f,(3+2*len(x),)+a[1:],(3+2*len(y),)+b[1:]),v-w)
    else:
        tab = {(f,x+a,y+b):v-w for (f,x,y),v in row.items()}
    for size in range(4,0,-1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))!=size:
                continue
            for r,u,z,g in moves(f,x,y):
                add(tab,(r,u,z),v+g)
    return {(f,x,y):min(v,2+v%2) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=2 and v>=-16 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def main():
    states = [None]
    seen = []
    edges = 0
    for row in states:
        for turn in ((True,) if row is None else (False,True)):
            for a,b,w in letters(turn):
                nxt = step(row,a,b,turn,w)
                edges += 1
                assert max(nxt.values())>=0
                cover = dict(nxt)
                for (f,x,y),val in nxt.items():
                    if f<4:
                        for g in range(f):
                            if g|f==f:
                                add(cover,(g,x,y),val)
                if any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in seen):
                    continue
                seen.append(nxt)
                states.append(nxt)
    print(len(states),"states including root",edges,"edges")


if __name__ == "__main__":
    main()
