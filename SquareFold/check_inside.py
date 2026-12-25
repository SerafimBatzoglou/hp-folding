"""Every one-block plan with an intervening X on the Y arm rounds up."""

from check_hook_pairs import ROOT, advance, boundary


def inside():
    root = ROOT, 0, False
    seen, todo = {root}, [root]
    edges = marked = 0
    for rows, prev, flag in todo:
        if not prev:
            gaps = (5,)
        elif prev == 2:
            gaps = (6,)
        else:
            gaps = (2, 4, 6) if prev >= 5 else (4, 6)
        for d in gaps:
            # 16 is a flag for a split into two odd lengths >=3. It is
            # not a minimum length. Two unflagged gaps sum to at most 8.
            for letter in "LS" if not prev else "LSTls":
                e = 3 if not prev else (16 if letter.islower() else 4)
                tag = flag or e == 16 or (d == 6 and letter != "T")
                nxt = advance(rows, d, e, letter.upper(), True)
                assert any(v >= (0 if tag else -1) for _, _, _, v in boundary(nxt))
                edges += 1
                marked += tag
                q = nxt, min(d, 5), tag
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
    print("inside states", len(todo), "edges", edges, "round-up ends", marked)


if __name__ == "__main__":
    inside()
