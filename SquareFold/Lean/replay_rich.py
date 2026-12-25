"""Check branch parities and draw three actual completions of every terminal order."""

import re
from replay_books import check


def rich(m, t, a, b, line, total, extra=None):
    wordlen = 2 * m
    k = (b - a).bit_length() - 1
    r = m - a.bit_count()
    assert (1 << k) == b - a and not a % (1 << k) and r in (1, k)
    word = format(a + 2**r - 1, f"0{wordlen}b")[::-1]
    odd = {i for i, c in enumerate(word) if c != word[(i + 1) % wordlen]}
    tokens = iter(re.findall(r"\.(?:rich|simple) ⟨[^\]]*\]⟩|\.(?:odd|even) \d+", line))

    def visit(marked):
        op = next(tokens)
        if op.startswith((".odd", ".even")):
            tag, idx = op.split()
            j = int(idx)
            assert j < wordlen and j not in marked and ((j in odd) == (tag == ".odd"))
            minimum = 1 if j in odd else 2
            visit({**marked, j: minimum})
            visit({**marked, j: minimum + 2})
            return
        assert op.startswith((".rich", ".simple"))
        tree = op.startswith(".rich")
        if tree:
            assert odd.issubset(marked)
            total["two-ray leaves"] += 1
        steps = list(map(int, re.findall(r"\d+", op)[:2]))
        for code, row in re.findall(r"⟨\.(\w+),([0-9,]+)⟩", op):
            values = list(map(int, row.split(",")))
            assert len(values) == (4 if tree else 2)
            assert (not tree or values[:2] == values[2:]) and max(values) < wordlen
            steps.extend(["slide" if code == "right" else code, *values[:2]])
        assert len(steps) > 2
        if extra is not None:
            extra(word, marked, steps, t)
        for case in range(3):
            gaps = []
            for i in range(wordlen):
                gap = marked.get(i, (1 if i in odd else 2) + 2 * (case != 0))
                if gap > 2 and case == 2:
                    gap += 2 * ((3 * i + 5) % 13)
                gaps.append(gap)
            if max(gaps) == 1:
                gaps[next(i for i in range(wordlen) if i not in marked)] = 3
            value = check(gaps, steps)
            assert value >= t, (value, t, gaps, steps)
            total["fixed drawings"] += 1
        total["spacing leaves"] += 1

    visit({})
    assert next(tokens, None) is None
    total["fixed"] += 1
    total["refined"] += 1
