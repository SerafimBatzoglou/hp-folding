"""S73. Two complete drawings, unordered pairs of ray masks and weak promises."""

from functools import lru_cache
from itertools import combinations_with_replacement, product
from boundary_marks import price
from ledger import transitions


MASKS = list(combinations_with_replacement(range(4),2))


@lru_cache(None)
def offers(i,j,hooks):
    if hooks:
        from hook_credit import proof_options as moves
    else:
        moves = transitions
    table = []
    for f,g in MASKS:
        row = {}
        for a,s,_ in moves(i,j,f):
            for b,t,_ in moves(i,j,g):
                for k,(p,q) in enumerate(MASKS):
                    if (a&p==p and b&q==q) or (a&q==q and b&p==p):
                        row[k] = max(row.get(k,-100),s+t-1)
        table.append(list(row.items()))
    return table


def close(limit, *, hooks=False):
    if hooks:
        from hook_credit import price as pay
    else:
        pay = price
    # Start at arbitrary counters so the proof includes periodic initial values.
    states = [(a,b,(0,)*10) for a,b in product(range(limit+1),repeat=2)]
    reached = set(states)
    edges = 0
    for a,b,values in states:
        for i,j in product(range(7 if hooks else 6),repeat=2):
            u = max(0,a+(-1 if i in (4,5) else 1))
            v = max(0,b+(-1 if j in (4,5) else 1))
            charge = pay((i,u>limit),(j,v>limit),limit)
            out = [-100]*10
            for old,moves in zip(values,offers(i,j,hooks)):
                if old>=-1:
                    for k,delta in moves:
                        out[k] = max(out[k],min(1,old+delta-charge))
            assert out[0]>=0,(a,b,values,i,j,out,limit)
            nxt = min(u,limit),min(v,limit),tuple(out)
            if nxt not in reached:
                reached.add(nxt)
                states.append(nxt)
            edges += 1
    print("capacity",limit,len(states),"states",edges,"transitions")


if __name__=="__main__":
    close(1)
    close(2)
