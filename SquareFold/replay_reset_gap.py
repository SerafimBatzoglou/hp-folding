"""S117. Check a closed family with the independent physical left/right replay."""
from itertools import product
from replay_spaced_gap import extend
from replay_swing import stronger


def children(mode,s):
    # Modes 0,1 have not or have seen a Y singleton since the last
    # reversal. Modes 2 and 3 are a lone reversed opening and other reversals.
    units = [(4,),(4,2)]
    if mode<2 and s is not None:
        units.append((2,2))
    for a,b in product(units,repeat=2):
        m = int(mode==1 or len(b)==1)
        yield m,extend(s,a,b,mode>=2,2+len(a)*len(b),short=True)
    if mode==1:
        # Charge the extra half unit on the first feed instead.
        first = extend(s,(4,),(-1,2),False,5,short=True)
        yield 1,extend(first,(4,),(-1,),False,3,short=True)
    if mode<2:
        yield 2 if s is None else 3,extend(s,(4,),(4,),True,4,short=True)
    else:
        for a,b in product([2,4],repeat=2):
            yield 3,extend(s,(a,),(b,),False,2,short=True)


def replay():
    bank = [[] for _ in range(4)]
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
    print("final states, transitions, double-single transitions",len(final),n,len(bank[1]))


if __name__=="__main__":
    replay()
