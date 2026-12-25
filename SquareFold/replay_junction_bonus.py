"""S126. Separate closure proof in physical left/right coordinates."""
from itertools import product
from replay_spaced_gap import extend, twice
from replay_swing import stronger


def children(mode,s):
    # 0,1 ordinary, 2 reversed opening, 3 later reversal,
    # 4 after reversed -> base with two singles, 5 after a T mark.
    flip = mode in (2,3)
    same = s is not None and not flip
    normal = [(4,),(4,2)]
    right = normal+([(2,2)] if same else [])
    left = normal if mode==5 else right
    for a,b in product(left,right):
        m = int(mode in (1,4) or len(b)==1)
        if mode==3 and len(a)==len(b)==1:
            m = 4
        yield m,extend(s,a,b,flip,2+len(a)*len(b),short=True)
    if same:
        for gap in (2,4):
            yield 5,twice(s,gap)
            first = extend(s,(4,),(-6,2),False,5,short=True)
            yield 5,extend(first,(4,),(gap,2),False,4,short=True)
    if mode in (1,4):
        first = extend(s,(4,),(-1,2),False,5,short=True)
        yield 1,extend(first,(4,),(-1,),False,3,short=True)
    if flip:
        for a,b in product((2,4),repeat=2):
            yield 3,extend(s,(a,),(b,),False,2,short=True)
    elif mode!=5:
        yield 2 if s is None else 3,extend(s,(4,),(4,),True,4+int(mode==4),short=True)


def replay():
    bank = [[] for _ in range(6)]
    queue = [(0,None)]
    for mode,s in queue:
        if s is not None and s not in bank[mode]:
            continue
        for k,t in children(mode,s):
            assert max(t.values())>=(-2 if k==2 else -1)
            if any(stronger(t,u) for u in bank[k]):
                continue
            bank[k] = [u for u in bank[k] if not stronger(u,t)]+[t]
            queue.append((k,t))
    final = [queue[0]]+[(m,s) for m,B in enumerate(bank) for s in B]
    n = 0
    for mode,s in final:
        for k,t in children(mode,s):
            n += 1
            assert max(t.values())>=(-2 if k==2 else -1)
            assert any(stronger(t,u) for u in bank[k])
    print("final states, transitions, states per mode",len(final),n,[len(b) for b in bank])


if __name__=="__main__":
    replay()
