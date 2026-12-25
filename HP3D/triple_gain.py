"""Use the universal strip payment with overlapping positive triples."""
import crossing
from fold import score, split
from overlap import passes
import shells
import uniform


def counts(word):
    gaps = split(word)[1]
    flags = ''.join('1' if n else '0' for n in gaps)
    t = sum(flags.startswith('111', j) for j in range(len(flags)))
    z = sum(flags.startswith('11011', j) for j in range(len(flags)))
    return (word.count('H'), flags.count('1'), (flags+'0').count('10'),
            sum(n > 1 for n in gaps), z, t)


def premium(word):
    h, g, r, l, z, t = counts(word)
    return 1000*(6*g+r+225*l+8*z+20*t) >= 72001*h


def covered(word):
    return premium(word) or crossing.covered(word)


def fast(word):
    path = crossing.fast(word)
    if word.count('H') < 473 or passes(word, score(word, path), (3, 4)):
        return path
    return max((path, crossing.guarded_strip(word)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and
                                       passes(word, value, uniform.RATIO)):
        return path
    return shells.exact(word)
