"""A 3/4 test on gap triples. See CLEAN_CONE.md."""
import flag_cycles
from fold import score, split
import fourth_run as old
from fourth_run import RATIO, block, passes, upper
import shells

ALLOWED = frozenset("000 001 010 012 100 101 122 210 221 222".split())


def defects(word, allowed=ALLOWED):
    flags = ''.join(str(min(2, k)) for k in split(word)[1])
    return sum(flags[i:i+3] not in allowed for i in range(len(flags)-2))


def new_class(word):
    h = word.count('H')
    return bool(h and defects(word)*h.bit_length() <= h)


def covered(word):
    return new_class(word) or old.covered(word)


def compete(word, test):
    path = old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)) or not test(word):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((path, trial), key=lambda p: score(word, p))


def fast(word):
    return compete(word, new_class)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
