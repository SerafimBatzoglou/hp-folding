"""S94. Forward certificate for the extra final step from the S91 family."""
from itertools import product
from check_matched_edges import labels, TYPES, step, add
from matched_edges import terminal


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
    requests = {(TYPES[i][:1],TYPES[j][:1],terminal(i,j))
                for i,j in product(range(10),repeat=2)}
    for row in states[1:]:
        for a,b,w in requests:
            assert max(step(row,a,b,w-3).values())>=-1
    return len(states),count,len(requests)*(len(states)-1)


if __name__=="__main__":
    print("states, ordinary and final checks",check())
