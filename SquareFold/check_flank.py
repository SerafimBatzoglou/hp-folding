"""Prove S65 by enumerating the closure with one short side and two unused Y's."""

from check_hook_pairs import ROOT, advance, boundary


def induction(clusters=False):
    # Force a five-step exit from a pair entered at a three-step switch.
    root = ROOT, 0, False, False
    seen, todo = {root}, [root]
    edges = raised = 0
    for rows, last, force, multi in todo:
        if not last:
            gaps = (5,)
        elif last == 2:
            gaps = (3, 5, 6)
        elif last == 4:
            gaps = (3, 4, 5, 6)
        else:
            gaps = (2, 3, 4, 5, 6)
        for d in gaps:
            switch = bool(last and d%2)
            old = boundary(rows, True) if switch else rows
            for c in "LS" if d%2 else "LST":
                long = force and (not clusters or c=="L")
                y = (5 if long else 3) if d%2 else 4
                out = advance(old, d, y, c, flank=True)
                require = switch or multi
                assert any(v >= (0 if require else -1)
                           for *_, v in boundary(out, True))
                key = out, min(5,d), last == 3 and d == 2, require
                if key not in seen:
                    seen.add(key)
                    todo.append(key)
                edges += 1
                raised += require
    print("clusters", clusters, len(todo), "states,", edges, "transitions,", raised, "upper rounding checks")


if __name__ == "__main__":
    induction()
    advance.cache_clear()
    boundary.cache_clear()
    induction(True)
