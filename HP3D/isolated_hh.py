"""Apply the bonus for an HH step flanked on both sides by two positive gaps."""

import edit_strip
from fold import score, split
import guarded
import octahedral
from overlap import passes
import shells
import skip_strip

ERROR = 9354


def counts(word):
    gaps = split(word)[1]
    bits = [int(x > 0) for x in gaps]
    g = sum(bits)
    r = sum(x and (not i or not bits[i-1]) for i, x in enumerate(bits))
    long = sum(x >= 2 for x in gaps)
    z = sum(bits[i:i+5] == [1, 1, 0, 1, 1] for i in range(len(bits)-4))
    return word.count('H'), g, r, long, z


def new_class(word):
    h, g, r, long, z = counts(word)
    return h > 0 and 1000*(6*g+r+225*long+8*z-72*h) >= h


def lower(word):
    h, g, r, _, z = counts(word)
    if h < 132:
        return 0
    return (3*(714*h-72*g-112*r+4*z)-ERROR-47800+599)//600


def sufficient(word):
    """Check the direct strip comparison without using finite exceptions."""
    return word.count('H') >= 132 and 4*lower(word) >= 3*octahedral.upper(word)


def covered(word):
    return new_class(word) or edit_strip.covered(word)


def fast(word):
    if sufficient(word):
        return skip_strip.direct(word)
    path = edit_strip.fast(word)
    if word.count('H') < 132 or not new_class(word) or passes(word, score(word, path), (3, 4)):
        return path
    return max((path, skip_strip.direct(word)), key=lambda walk: score(word, walk))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
