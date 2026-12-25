"""S119. Finite induction in coordinates with X first. All balances in half contacts."""
from functools import cache

from check_swing import add, moves


@cache
def choices(f,x,y):
    out = set(moves(f,x,y))
    # 6 marks a gap with an intervening X. Use the S114 single or double.
    if f<4 and not x[0]%2 and 6 in y:
        for i in range(1,len(x)+1):
            for j in range(1,len(y)+1):
                if sum(x[:i])>=4 and 6 in y[:j]:
                    out.add((3 if f&2 else 1,x[i:],y[j:],4))
                    if y[j:j+1]==(2,):
                        out.add((4,x[i:],y[j+1:],6))
    return tuple(out)


def step(row,a,b,w):
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):2-w, (2,a,()):4-w, (4,a,()):4-w}
        if a:
            tab.update({(f,(),b):4-w for f in (int(a[0]==2),5)})
    elif a[0]%2:
        tab = {}
        for (f,x,y),v in row.items():
            if sum(x)%2 or sum(y)%2:
                continue
            # New X on old Y arm. Do not count any hooks in skipped gaps.
            p = (a[0]+2*len(y),)+a[1:]
            q = (b[0]+2*len(x),)+b[1:]
            add(tab,((0,2,1,3,5,4)[f],p,q),v-w)
    else:
        tab = {(f,x+a,y+b):v-w for (f,x,y),v in row.items()}
    for size in range(4,0,-1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))==size:
                for r,u,z,g in choices(f,x,y):
                    add(tab,(r,u,z),v+g)
    return {(f,x,y):min(v,2+v%2) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=2 and v>=-16 and not (
                f<3 and any(f|j==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def letters(short,prev):
    for d in ([2,4] if prev else [])+[5 if prev=="C" else 3]:
        if d==2 and short:
            continue
        if d%2:
            gaps = (3,)
        elif prev=="A4":
            gaps = (2,6)
        elif prev.startswith("A"):
            gaps = (2,4,6)
        else:
            gaps = (4,6)
        for e in gaps:
            yield (d,),(e,2),4,"A"+str(e)
            if e!=2:
                if prev!="A6" or e!=4:
                    yield (d,),(e,2),3,"B"
                for t in ((4,) if d==2 else (2,4)):
                    yield (d,t),(e,2),6,"C"


def main():
    states = [(None,False,"")]
    seen = {}
    edges = 0
    for row,short,prev in states:
        for a,b,w,letter in letters(short,prev):
            nxt = step(row,a,b,w)
            edges += 1
            assert max(nxt.values())>=0
            old = seen.setdefault((a[-1]==2,letter),[])
            cov = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for j in range(f):
                        if j|f==f:
                            add(cov,(j,x,y),v)
            if any(all(cov.get(k,-99)>=v for k,v in rec.items()) for rec in old):
                continue
            old.append(nxt)
            states.append((nxt,a[-1]==2,letter))
    print(len(states),"states with root",edges,"edges")


if __name__=="__main__":
    main()
