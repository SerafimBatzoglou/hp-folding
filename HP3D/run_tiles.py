"""Dense FCC folds for small polar populations and long H runs. See TILES.md."""
from functools import cache
from itertools import product
from string import ascii_letters
from fold import gap,score,split
from special import cube_side
from long_window import solve as previous
from tile_words import PATHS

V=dict(enumerate((-63,-51,-39,-31,-25,-18,-14,-6,-2,0,0,0,0,0,0),20))
V[0]=-268


def dense(s):
    """Snake the portion from first to last H through a nearly cubic box."""
    lead,runs,tail=split(s)
    if lead==len(s):
        return [(i,0,0) for i in range(len(s))]
    n=len(s)-lead-tail
    w=cube_side(n)
    plane=[(x,y) for y in range(w) for x in
           (range(w) if y%2==0 else range(w-1,-1,-1))]
    walk=[(0,0,z) for z in range(-lead,0)]
    for z in range((n+w*w-1)//(w*w)):
        row=plane[::-1] if z%2 else plane
        walk.extend((x,y,z) for x,y in row[:n-z*w*w])
    x,y,z=walk[-1]
    walk.extend((x,y,z+i+1) for i in range(tail))
    return walk


@cache
def plane(k,j):
    return tuple(divmod(ascii_letters.index(c),6) for c in PATHS[k][j])


@cache
def inside(k):
    p=set(plane(k,0))
    return sum((x+i,y+j) in p for x,y in p for i,j in ((1,0),(0,1),(1,-1)))


@cache
def between(i,j):
    if i==0:
        return 0
    p=set(plane(i,0))
    return sum((x+a,y+b) in p for x,y in plane(j,0) for a,b in ((0,0),(1,0),(0,1)))


@cache
def options(n):
    return tuple(word for k in (2,3) for word in product(range(20,35),repeat=k)
                 if sum(word)==n)


def credit(i,word):
    return sum(inside(b)+between(a,b) for a,b in zip((i,)+word,word))


@cache
def select(i,n,final):
    def value(word):
        return 4*credit(i,word)+(0 if final else V[word[-1]])
    return max(options(n),key=value)


def blocks(n):
    if n<44:
        raise ValueError('Need a run of at least 44')
    while n>=92:
        yield 48
        n-=48
    yield n


def tiles(s):
    """Cover every run by small stacks. Requires every H run to have size >=44."""
    lead,gaps,tail=split(s)
    if lead==len(s):
        return [(i,0,0) for i in range(lead)]
    walk=[(0,1,z) for z in range(-lead,0)]
    z=prev=count=0
    for m in gaps+[None]:
        count+=1
        if m==0:
            continue
        pieces=list(blocks(count))
        for j,n in enumerate(pieces):
            word=select(prev,n,m is None and j+1==len(pieces))
            for k,idx in zip(word,(0,-1) if len(word)==2 else (0,1,2)):
                path=plane(k,0)[::-1] if idx<0 else plane(k,idx)
                walk.extend((x,y,z) for x,y in path)
                z+=1
            prev=word[-1]
        if m is not None:
            # A run occupies at least two levels, so all ladders have disjoint heights.
            walk.extend(gap(m,(-1,1,z),(-1,1,z-1),(-1,1,z),(-1,0,0)))
        count=0
    walk.extend((0,1,z+i) for i in range(tail))
    return walk


def solve(s):
    w=previous(s)
    for f in (dense,tiles):
        if f==tiles and any(0<len(r)<44 for r in s.split('P')):
            continue
        w=max((w,f(s)),key=lambda path:score(s,path))
    return w


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
