"""Include arbitrary pure single groups. See SINGLE_GROUPS.md."""
import clean_cone
from clean_cone import RATIO, passes, upper
from fold import score
import shells
import single_long

ALLOWED = single_long.ALLOWED | {"011", "110", "111"}


def defects(word):
    return clean_cone.defects(word, ALLOWED)


def new_class(word):
    h = word.count('H')
    return bool(h and defects(word)*h.bit_length() <= h)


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
