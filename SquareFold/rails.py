"""Exact mixed-spacing construction for two long-spaced arms and an HPH core."""

from strip import path, score


def rail(lengths):
    # Translate each spacing to the diagonal band at its starting point.
    out = [(0, 1)]
    for d in lengths:
        assert d >= 4 and d % 2 == 0
        t, r = divmod(d - 4, 4)
        steps = "UL" * (t + (r == 2)) + ("UR" if r else "UU") + "RD" * t + "RR"
        for c in steps:
            x, y = out[-1]
            dx, dy = {"U": (0, 1), "D": (0, -1), "R": (1, 0), "L": (-1, 0)}[c]
            out.append((x + dx, y + dy))
    return out


def identify(h):
    if not h or len(h) % 4:
        return
    k = len(h) // 4
    gaps = [v - u for u, v in zip(h, h[1:])]
    if (
        all(t % 2 == 0 and t >= 4 for t in gaps[: k - 1] + gaps[3 * k :])
        and all(t == 2 for t in gaps[k : 3 * k - 1])
        and gaps[k - 1] % 2
        and gaps[k - 1] >= 3
        and gaps[3 * k - 1] % 2
        and gaps[3 * k - 1] >= 5
    ):
        return k, gaps


def triple(word):
    for direction in (1, -1):
        w = word[::direction]
        h = [i for i, c in enumerate(w) if c == "H"]
        found = identify(h)
        if not found:
            continue
        k, gaps = found
        s = 2 * k - 1
        a = (gaps[k - 1] - 1) // 2
        b = (gaps[3 * k - 1] - 3) // 2
        left = rail(gaps[: k - 1][::-1])
        right = [(y - 1, x - 1) for x, y in rail(gaps[3 * k :][::-1])]
        v = [(s - 1, s + j) for j in range(h[0], 0, -1)] + left[::-1]
        v += path((0, 1), (-a, 1), (-a, 0), (0, 0))
        for i in range(s):
            v += [(i + 1 - i % 2, i + i % 2), (i + 1, i + 1)]
        v += path((s, s), (s + b, s), (s + b, s - 2), (s - 1, s - 2))
        v += right[-2::-1]
        v += [(0, -1 - j) for j in range(1, len(w) - h[-1])]
        assert score(w, v) >= 4 * k - 1
        return v[::direction]
    return None
