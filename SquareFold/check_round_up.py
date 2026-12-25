"""Finite proof of rounding up with a switch or a spare singleton.

Every table entry is a lower bound for twice the score minus the cost of
the input read so far. None of the three searches has a depth cutoff.
"""

from functools import lru_cache

from priced import choices

DEAD = -1000
START = "NCVO"
FINISH = ("NYC", "C", "V")


@lru_cache(None)
def paths(f, d, e, r):
    return tuple(choices(f, d, e, r))


@lru_cache(None)
def advance(records, letter):
    """Feed one unit. The first has an odd join, represented by 3."""
    pair = letter.upper() != "L"
    first = letter.islower()
    gap = 3 if first else 2 if letter == "T" else 4
    pending = (gap, 2) if pair else (gap,)
    table = {}
    for f, i, w, v in records:
        key = f, i + 1, w + pending
        table[key] = max(table.get(key, DEAD), v - 3 - pair)
    # Any number of moves on the pending lists, in topological order.
    for remaining in (2, 1):
        for (state, i, g), v in list(table.items()):
            if i != remaining or not g:
                continue
            d = 3 if g[0] == 3 else 4
            for k in range(1,min(len(g),3)+1):
                # A single or a double ending at k, skipping at most one Y.
                for first in range(1,min(k,2)+1):
                    e = g[0] if first==1 else 5 if d==3 else 4
                    r = 0 if k==first else g[first] if k==first+1 else 4
                    for out, _, pay in paths(state, d, e, r):
                        key = out, i - 1, g[k:]
                        table[key] = max(table.get(key, DEAD), v + 2 * pay)

    return tuple(sorted(
        (f, i, w, min(v, 2 + v % 2))
        for (f, i, w), v in table.items()
        if i <= 1 and len(w) <= 2 + i and v >= -4 - 4 * i
    ))


def summary(a):
    return tuple(max([v for g, i, w, v in t if not i and len(w) <= 1 and g in goals]
                     + [DEAD]) for t in a for goals in FINISH)


def raw():
    # Four independent starting conditions for the same block.
    root = tuple(((f, 0, (), 0),) for f in START)
    ids, todo = {root: 0}, [root]
    outputs, trans = [], []
    for t in todo:
        outputs.append(summary(t))
        row = []
        for c in "ls" if t == root else "LST":
            u = tuple(advance(r, c) for r in t)
            if u not in ids:
                ids[u] = len(todo)
                todo.append(u)
            row.append(ids[u])
        trans.append(tuple(row))
    assert all(0 not in z for z in trans)
    print("block states, different summaries", len(todo), len(set(outputs)))
    advance.cache_clear()
    return trans, outputs


def quotient(trans, out):
    labels = out
    while True:
        part = {}
        q = [part.setdefault(x, len(part)) for x in labels]
        labels = [(q[i], tuple(q[j] for j in row)) for i, row in enumerate(trans)]
        if len(set(labels)) == len(part):
            break
    # Every quotient class must have a single well-defined rule.
    table = [None] * len(part)
    for i, row in enumerate(trans):
        value = out[i], tuple(q[j] for j in row)
        assert table[q[i]] is None or table[q[i]] == value
        table[q[i]] = value
    assert q[0] == 0 and q.count(0) == 1
    print("quotient", len(table))
    return [r for v, r in table], [v for v, r in table]


def transformations(trans):
    # A cluster of length 1+2k is L followed by k T's, 2+2k uses S.
    known = {}
    for c in (0, 1):
        row = tuple(x[c] for x in trans)
        length = c + 1
        while row not in known:
            assert 0 not in row
            known[row] = length
            row = tuple(trans[j][2] for j in row)
            length += 2
    print("cluster representatives", sorted(known.values()))
    return list(known)


def pair_summaries(maps, outputs):
    """Move one reader forward, the other against its transition arrows."""
    n = len(outputs)
    edges = []
    for f in maps:
        back = [[] for _ in outputs]
        for src, target in enumerate(f):
            back[target].append(src)
        edges.append((f, back))
    codes = {v: k for k, v in enumerate(sorted(set(outputs)))}
    # Column j carries bits for possible reverse final outputs. The
    # reverse reader must reach the initial state 0 when the word ends.
    todo = [(0, j, 1 << codes[outputs[j]]) for j in range(1, n)]
    seen = {(i, j): bits for i, j, bits in todo}
    for i, j, bits in todo:
        for f, back in edges:
            for prev in back[j]:
                key = f[i], prev
                old = seen.get(key, 0)
                if bits & ~old:
                    seen[key] = bits | old
                    todo.append((*key, bits & ~old))
    pairs = set()
    for i in range(1, n):
        bits = seen.get((i, 0), 0)
        for v, k in codes.items():
            if bits & (1 << k):
                pairs.add((outputs[i], v))
    assert pairs and all((b, a) in pairs for a, b in pairs)
    print("reader states, summary pairs", len(seen), len(pairs))
    return pairs


def lower_envelope(pairs):
    def weaker(p, q):
        return all(x <= y for a, b in zip(p, q) for x, y in zip(a, b))

    result = [p for p in pairs if not any(q != p and weaker(q, p) for q in pairs)]
    assert all(any(weaker(r, p) for r in result) for p in pairs)
    print("minimal pairs", len(result))
    return sorted(result)


def extend(scores, matrix, reverse=False):
    out = [DEAD] * (4 if reverse else 3)
    for k, v in enumerate(matrix):
        i, j = divmod(k, 3)
        if reverse:
            i, j = j, i
        if scores[i] != DEAD and v != DEAD:
            out[j] = max(out[j], min(4, scores[i] + v))
    return tuple(v if v >= -6 else DEAD for v in out)


def chain(pairs):
    root = ((DEAD, DEAD, DEAD, 0), (0, 0, 0, DEAD), False)
    todo, seen = [root], {root}
    worst = 100
    for left, right, nonempty in todo:
        for m, rev in pairs:
            a = extend(left, m) + (DEAD,)
            b = extend(right, rev, True)
            v = max(max(a),b[3])
            if nonempty:
                assert v>=0
                worst = min(worst,v)
            z = (a,b,True)
            if z not in seen:
                seen.add(z)
                todo.append(z)
    print("chain states, transitions, multi-block minimum",
          len(todo),len(todo)*len(pairs),worst)


def spare():
    # Drop one center at the first odd cluster, charging its L just one
    # half-unit. The first odd cluster is tracked separately from later ones.
    initial = (("O",0,(),0),)
    todo = [(initial,0)]
    seen = set(todo)
    tested = 0
    for rec,status in todo:
        for odd in (False,True):
            if odd and not status:
                gap = 3 if rec==initial else 4
                q = tuple((f,i,w+(gap,),v-1) for f,i,w,v in rec)
            else:
                t = "L" if odd else "S"
                q = advance(rec,t.lower() if rec==initial else t)
            tag = status+odd
            if tag==3:
                tag=1
            # Enumerate every possible cluster by appending T until repetition.
            local = set()
            while q not in local:
                local.add(q)
                tested += 1
                if tag==2:
                    assert max(summary((q,)))>=0
                if (q,tag) not in seen:
                    todo.append((q,tag))
                    seen.add((q,tag))
                q = advance(q,"T")
    print("one fewer center, states and extensions",len(todo),tested)


if __name__=="__main__":
    tr,out = quotient(*raw())
    pairs = pair_summaries(transformations(tr),out)
    chain(lower_envelope(pairs))
    spare()
