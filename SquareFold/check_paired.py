"""Cross-check the two endings against a larger search and physical index pairs."""

from collections import Counter
from random import Random

from audit_bridge import legal, selections
from bridge import bound, estimate, select
from check_hook_pairs import ROOT, advance, boundary
from check_joined import recount
from hook_pairs import draw, eligible
from paired import endings, improve
from priced import blocks, both, maximum


def induction():
    # Label 8 stands for all even advances >=6. This prevents the S59
    # checker from assuming a hook at the exact label 6.
    todo = [(ROOT, 0)]
    seen = set(todo)
    edges = 0
    for rows, flag in todo:
        gaps = (3,) if not flag else (3, 4, 8, 2) if flag == 1 else (3, 4, 8)
        for d in gaps:
            for c in "S" if d == 3 else "ST":
                out = advance(boundary(rows) if d == 3 else rows,
                              d, 3 if d == 3 else 4, c)
                assert any(v >= 0 for *_, v in boundary(out))
                key = out, 1 if d in (3, 8) else 2 if d == 2 else flag
                if key not in seen:
                    seen.add(key)
                    todo.append(key)
                edges += 1
    print(len(todo), "states,", edges, "transitions", flush=True)


def arithmetic():
    count = 0
    for x in range(601):
        for b in range(301):
            f = bound(x, b)
            assert f >= estimate(x, b)
            if b:
                assert f >= bound(x, b-1)
            m = min(x, 2*b)
            if m >= 3:
                assert 16*f >= 3*(2*m + (1 if x == 2*b else 2)), (x,b,f)
            if x and m >= 4:
                assert 16*bound(x-1, b) >= 3*(2*m + (1 if x == 2*b else 2))
            count += 1
    print(count, "count checks", flush=True)


def positions(tokens, rng):
    i = rng.randint(0, 2)
    u = []
    spent = False
    last = None
    for c in tokens:
        if last is not None:
            if last != c:
                gap = rng.choice([3, 3, 3, 3, 5, 7, 9])
            elif c == "X":
                gap = rng.choice([4, 4, 4, 6, 8, 10] + ([] if spent else [2]*10))
            else:
                gap = rng.choice([2, 2, 4, 4, 6, 12])
            spent = gap == 2 or gap == 4 and spent
            i += gap
        sites = (i,) if c == "X" else (i, i+2)
        u.append((c, sites))
        i = sites[-1]
        last = c
    return u


def physical():
    rng = Random(5910344)
    stats = Counter()
    for k in range(1200):
        # Half prescribed matchings with forced short turns. Half DP
        # matchings, to include skips and cuts that cross the padding.
        if k % 2:
            a = "".join(rng.choice(["X","S"])*rng.randint(1, 7)
                        for _ in range(rng.randint(1, 6)))
            tokens = a + "".join("S" if c == "X" else "X" for c in a[::-1])
            pairs = [(i, len(tokens)-1-i) for i in range(len(a))]
        else:
            ts = list("X"*rng.randint(2, 35)+"S"*rng.randint(1, 23))
            rng.shuffle(ts)
            tokens = "".join(ts)
            _, pairs = maximum(tokens)
            assert len(pairs) >= bound(tokens.count("X"), tokens.count("S"))
        u = positions(tokens, rng)
        h = [i for _, sites in u for i in sites]
        hs = set(h)
        p = next(sites[0] % 2 for c, sites in u if c == "X")
        assert legal(h, p, True)
        n = h[-1] + 1 + rng.randint(0, 3)
        word = "".join("H" if i in hs or k%3 == 1 and rng.randrange(3) == 0
                       else "P" for i in range(n))
        ring = n+4+n%2
        stats["outside S53 and both S59 choices"] += (
            not legal(h,p) and not any(eligible(h,t,ring) for t in (0,1)))
        for plan in both(blocks(u,pairs)):
            for moves in endings(plan, ring):
                v, raw = draw(word, moves)
                contacts = recount(word, v)
                claims = {tuple(sorted(edge)) for edge in raw}
                assert len(claims) == len(raw) == 2*len(pairs)
                assert claims <= contacts and all(set(edge) <= hs for edge in claims)
                stats["walks"] += 1
                stats["claims"] += len(claims)
                pending = False
                for _, _, _, _, d, e, r, move, _ in moves:
                    if pending:
                        stats["carry"] += d == 4
                        stats["clear"] += d >= 6 and d%2 == 0
                        stats["short exit"] += d%2 and e == 3
                    if d == 2 and move == "right":
                        stats["slides"] += 1
                        pending = True
                    elif d != 4:
                        pending = False
                stats["pending at cap"] += pending
        if k%5 == 0:
            chosen = select(word,p,free_joins=True)
            x = sum(c=="X" for c,_ in chosen)
            assert bound(x,len(chosen)-x) >= bound(tokens.count("X"), tokens.count("S"))
            v = improve(word, [(j,0) for j in range(n)])
            assert len(recount(word,v)) >= 2*bound(x,len(chosen)-x)
            stats["selection walks"] += 1
    assert min(stats.values()) > 0
    print(stats)


if __name__ == "__main__":
    induction()
    arithmetic()
    selections(15, free_joins=True)
    physical()
