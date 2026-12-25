"""S105. Check every transition of the two orientations with the S83 move generator."""
from itertools import product
from check_swing import step,add


def feeds(row,flipped):
    L,S,T,Z = (4,),(4,2),(2,2),(2,)
    base = [L,S]+([T] if row is not None and not flipped else [])
    for a,b in product(base,repeat=2):
        yield a,b,False,0
    if flipped:
        for a,b in product([L,Z],repeat=2):
            yield a,b,True,-1
    else:
        yield L,L,True,1


def check():
    states = [(None,False)]
    keep = [[],[]]
    count = 0
    for row,flipped in states:
        for a,b,reverse,extra in feeds(row,flipped):
            nxt = step(row,a,b,flipped!=reverse)
            nxt = {k:v-extra for k,v in nxt.items()}
            count += 1
            assert max(nxt.values())>=(-2 if row is None and reverse else -1)
            cover = dict(nxt)
            for (f,x,y),val in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),val)
            if any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in keep[reverse]):
                continue
            keep[reverse].append(nxt)
            states.append((nxt,reverse))
    return len(states),count


if __name__=="__main__":
    print("states with root, transitions",check())
