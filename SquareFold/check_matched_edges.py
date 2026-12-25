"""S91 symmetric drawing certificate. Physical labels in the S88 convention."""
from itertools import product
from check_coupled_marks import step, add, PLAIN, SPECIAL, D, T

TYPES = PLAIN+SPECIAL+[(D,T),(T,T)]


def labels(root):
    for a,b in product(range(2 if root else 3),repeat=2):
        yield a,b,0
    if root:
        return
    for i,j in product(range(3,8),repeat=2):
        if 3 in (i,j):
            yield i,j,2
        elif 4 in (i,j):
            if 6 not in (i,j):
                yield i,j,2
        elif {i,j}!={5,6}:
            yield i,j,1
    for i in (1,2):
        yield i,4,1
        yield 4,i,1
    for i,j in product((8,9),repeat=2):
        yield i,j,2


def check():
    states = [None]
    count = 0
    for row in states:
        for i,j,w in labels(row is None):
            nxt = step(row,TYPES[i],TYPES[j],w)
            count += 1
            assert max(nxt.values())>=-1
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            if not any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in states[1:]):
                states.append(nxt)
    return len(states),count


if __name__=="__main__":
    print("states including root, closed edges",check())
