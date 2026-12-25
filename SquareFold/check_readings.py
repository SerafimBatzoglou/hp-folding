"""Try adversarial concatenations in both directions of the same nested plan."""

from collections import Counter
from itertools import product

from priced import both, bound, optimize

# An S has two partners. T is an S reached from the last partner by two
# steps. L has one partner. Lowercase starts an orientation change.
MOTIFS = ("LTsSLSSlL", "LTsSLSSlSL", "LTsSLSSlSSL", "LLSLSLSSlL",
          "LTsSLSSlLL", "LTsSLSSlLLL", "LTsSLSSlLLLSS")


def make(pattern):
    pos, s, blocks = [0, 0], 1, []
    for i, letter in enumerate(pattern):
        if not i or letter.islower():
            if i:
                s *= -1
            blocks.append((s, [], []))
        if i:
            for j in (0, 1):
                distance = 3 if letter.islower() else 4
                if letter == "T" and j == (s == 1):
                    distance = 2
                pos[j] += distance
        blocks[-1][1].append(pos[s == -1])
        blocks[-1][2].append(pos[s == 1])
        if letter.upper() != "L":
            pos[s == 1] += 2
            blocks[-1][2].append(pos[s == 1])
    n = sum(pos) + 4
    for s, x, y in blocks:
        arm = y if s == 1 else x
        arm[:] = [n - 1 - i for i in arm]
    return blocks, n + 4 + n % 2


def mirror(pattern):
    plan, _ = make(pattern)
    out = []
    for s, _, ys in both(plan)[1]:
        i = 0
        while i < len(ys):
            j = i + 1
            while j < len(ys) and s * (ys[j-1] - ys[j]) == 2:
                j += 1
            length = j - i
            letter = "L" if length % 2 else "S"
            if i == 0 and out:
                letter = letter.lower()
            out.append(letter + "T" * ((length-1)//2))
            i = j
    return "".join(out)


def check():
    trials = set(MOTIFS)
    for a in MOTIFS:
        for b in map(mirror, MOTIFS):
            for k in range(5):
                for gap in map("".join, product("SsLl", repeat=k)):
                    trials.add(a + gap + b)
                    trials.add(a + gap + b[0].lower() + b[1:])
                    trials.add(b + gap + a)
                    trials.add(b + gap + "l" + a[1:])
    c = Counter()
    for pat in sorted(trials):
        g, n = make(pat)
        target = 2 * len(pat) - (pat.upper().count("L") + 1) // 2
        forward, _ = optimize(g, n)
        assert forward >= bound(g, n)[0]
        c["sequences"] += 1
        if forward < target:
            other = both(g)[1]
            v, _ = optimize(other, n)
            assert v >= bound(other, n)[0]
            assert v >= target, (pat, target, forward, v)
            c["reverse recoveries"] += 1
    print(c)


if __name__ == "__main__":
    check()
