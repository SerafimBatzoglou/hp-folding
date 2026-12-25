"""A first-layer test for routing every assignment of sizes to at most 24 pairs."""

from outward import assign, exits, Obstruction


def initial(pairs):
    live = {}
    taken = set()
    for i, (a, b) in enumerate(pairs):
        if a in taken or b in taken or len(exits(a) & exits(b)) != 1:
            raise ValueError('Need disjoint adjacent pairs')
        taken.update((a, b))
        live[i] = a, b
    return live


def graph(live):
    required = {}
    for i, (a, b) in live.items():
        required[i], = exits(a) & exits(b)
    used = set(required.values())
    return required, {i: sorted((exits(a) | exits(b))-used) for i, (a, b) in live.items()}


def choices(live):
    try:
        return assign(graph(live)[1])
    except Obstruction:
        return None


def universal(pairs):
    live = initial(pairs)
    if len(live) > 24:
        raise ValueError('The exact test is proved through 24 pairs')
    return choices(live) is not None


def color(p):
    return (p[0]-p[1])%3


def advance(live, extra):
    """Make the child universally routable, changing at most four exits."""
    if len(live) > 24:
        raise ValueError('Use at most 24 pairs')
    fixed, allowed = graph(live)
    assert len(set(extra.values())) == len(live) and all(extra[i] in allowed[i] for i in live)

    def place(i, t):
        return (t, fixed[i]) if t in exits(live[i][0]) else (fixed[i], t)

    new = {i: place(i, t) for i, t in extra.items()}
    common, options = graph(new)
    try:
        return new, assign(options), []
    except Obstruction as exc:
        inside = exc.requests

    # Each common site of an outside pair touching the deficient set
    # corresponds to exactly one blocking triangle.
    interior = {p for i in inside for p in new[i]}
    neighbor = set().union(*(exits(p) for p in interior))
    ring = [i for i in new if i not in inside and common[i] in neighbor]
    occupied = {p for e in new.values() for p in e}
    missing, = set(range(3))-{color(p) for i in ring for p in new[i]}
    needed = len(live)-10-sum(color(p) == missing for p in occupied)
    assert 1 <= needed <= 4
    changed = []
    for i in ring:
        # The old endpoint below both sites has one further successor.
        x = max(p[0] for p in new[i])
        y = max(p[1] for p in new[i])
        c, = exits((x, y))-set(new[i])
        assert color(c) == missing
        if c not in occupied:
            assert c in allowed[i]
            new[i] = place(i, c)
            occupied.add(c)
            changed.append(i)
            if len(changed) == needed:
                break
    assert len(changed) == needed
    assert all(sum(color(p) == t for edge in new.values() for p in edge) >= len(live)-10
               for t in range(3))
    return new, assign(graph(new)[1]), changed


def route(data):
    """Return paths on a universally routable set, or None if the test fails."""
    data = list(data)
    if any(m < 2 or not isinstance(m, int) for _, _, m in data):
        raise ValueError('Sizes are integers of at least two')
    if len(data) > 24:
        raise ValueError('Use at most 24 pairs')
    live = initial((a, b) for a, b, _ in data)
    extra = choices(live)
    if extra is None:
        return None
    paths = [[] for _ in data]
    ends = [[] for _ in data]
    depth = 0
    while live:
        pending = {}
        for i, (a, b) in live.items():
            size = data[i][2]-2*depth
            paths[i].append((*a, depth))
            ends[i].append((*b, depth))
            if size == 3:
                c, = exits(a) & exits(b)
                paths[i].append((*c, depth+1))
            if size >= 4:
                pending[i] = a, b
        # The virtual continuations include pairs finishing at this step.
        if pending:
            new, extra, _ = advance(live, extra)
            extra = {i: extra[i] for i in pending}
            live = {i: new[i] for i in pending}
        else:
            break
        depth += 1
    return [a+b[::-1] for a, b in zip(paths, ends, strict=True)]
