"""S124. Check the five invariant rows against independent geometric rules."""
from itertools import product

# Bits 1,2 represent the two exterior rays. Entries include all weakenings.
rows = ((0,-1,-1,-1),(0,0,-1,-1),(0,-1,0,-1),(0,0,-1,-2),(0,-1,0,-2))
base = ((0,-1,-1,0),(0,-1,0,1),(0,0,-1,1),(-1,-1,-1,1))
alphabet = [(0,k) for k in range(4)]+[(s,m) for s in (1,2) for m in (0,4)]+[(3,0)]


def routes(mask,short,mark):
    """Enumerate the moves by hand. Do not use ledger or solver tables."""
    # Link, then the two slides.
    yield (mask|short) if short else 3,0
    for side in (1,2):
        if mask&side and ((3-side)&(short|mask)):
            yield short&side,1+int(mark==4 and side==short)
    if mark==4 and (mask|short)==3:
        yield 3,1  # end mark in lower excursion
    if mark in (1,2):
        yield 3-mark,1
        if mask&mark:
            yield 3,1
    if mark==3:
        yield 0,3
        if mask==3:
            yield 3,3


def verify():
    checks = 0
    for i,start in enumerate(rows):
        for short,mark in alphabet:
            wanted = base[min(3,i)][short]+(0,1,1,5,2)[mark]
            target = short if short!=3 else (4 if i in (2,4) else 3)
            for required,floor in enumerate(rows[target]):
                best = max(start[f]+2*gain-1-wanted for f in range(4)
                           for out,gain in routes(f,short,mark)
                           if out&required==required)
                assert best>=floor,(i,short,mark,required,best,floor)
                checks += 1
    print(len(rows),"rows",len(alphabet),"letters",checks,"verified inequalities")


def arithmetic():
    # Check both endpoint residues and the exact normalized expansions.
    count = 0
    for m in range(2,151):
        for d in range(10):
            u = 2*m+1+(d>0)
            assert 2*((3*u+7)//8-1)*2<=3*m+(1 if not d else 2)
            n = m+d
            for a,b in product((0,m//2,m,n),(0,m//3,m)):
                for r in (0,m//4,m):
                    c = min(a,m)
                    q = 3*a*b-m*a-n*b+r*(m+n-a-b)+3*r*r
                    p = 3*c*b-m*(c+b)+r*(2*m-c-b)+3*r*r
                    assert q>=p-m*d
                    assert 12*p==4*(8*r*r+4*m*r-m*m)-9*(c-b)**2+(3*(c+b)-2*(m+r))**2
                    count += 1
    print(count,"arithmetic checks")


if __name__=="__main__":
    verify()
    arithmetic()
