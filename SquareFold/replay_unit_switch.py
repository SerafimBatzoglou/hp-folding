"""Independent S85 induction with its own geometry table and state search."""
from itertools import product

# H masks expressed relative to the physical center arm. 9 is vertical.
V = 9


def routes(f,d,e,t):
    if d%2:
        if f==V:
            if d==1:
                yield (V if t else 3),1+bool(t)
            elif t:
                yield (2 if t==2 else 0),2
        elif d==1:
            if f in (1,3):
                yield (V if t else 1),2+bool(t)
        else:
            yield (V if t else 3),1+bool(t)
            if not t and f==3:
                yield 0,3
            if t and d>=5:
                yield (2 if t==2 else 0),2
            if t==2 and f in (1,3):
                yield 3,2
        return
    assert d==4
    if f==V:
        if e==2 or t==2:
            yield (V if t else 3),1+bool(t)
    elif t:
        if e>=4:
            yield V,2
        if e==2 or f in (2,3):
            yield (2 if t==2 else 0),2
    else:
        yield 3 if e>=4 else (f|2),1
        if f==3 and e==2:
            yield 2,2


def advance(state,change,first,length):
    table = {}
    for (mask,pending),v in state.items():
        d = 4 if not change else first+2*pending
        e = 3 if change else first
        for leave in range(length):
            gap = e+2*(length-1-leave)+2*pending*(not change)
            options = [(gap,0)]
            if length==2 and not leave:
                options.append((gap-2,2))
            if pending and not change:
                options.append((2,gap-2))
            for front,tail in options:
                for h,score in routes(mask,d,front,tail):
                    w = min(1,v+score-length)
                    if w>=-1:
                        for g in ([h] if h==V else range(4)):
                            if g|h==h:
                                table[g,leave] = max(w,table.get((g,leave),-2))
    assert max(table.values())>=0
    return table


def main():
    q = [{(3,0):0},{(V,0):0,(2,0):0,(3,1):-1}]
    total = 0
    for node in q:
        for d,k in product(range(1,5),(1,2)):
            out = advance(node,d%2,d,k)
            if out not in q:
                q.append(out)
            total += 1
    print(len(q),"reachable states,",total,"transitions")


if __name__=="__main__":
    main()
