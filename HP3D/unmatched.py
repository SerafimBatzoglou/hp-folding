"""3/4 for sparse matchings of long and zero gaps. See UNMATCHED.md."""
import clean_cone
from clean_cone import RATIO, passes, upper
from fold import score, split
import shells


def defects(word):
    flags = [min(k, 2) for k in split(word)[1]]
    i = n = 0
    while i+1 < len(flags):
        if abs(flags[i]-flags[i+1]) == 2:
            n += 1
            i += 2
        else:
            i += 1
    return n


def new_class(word):
    h = word.count('H')
    return bool(h and defects(word) <= 1+h//h.bit_length())


def covered(word):
    return new_class(word) or clean_cone.old.covered(word)


def fast(word):
    return clean_cone.compete(word, new_class)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
