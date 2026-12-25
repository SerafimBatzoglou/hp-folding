"""Account for isolated matched 2's and nearby runs of zeros. See BUFFERED_MATCHES.md."""
import clean_cone
from clean_cone import RATIO, upper, passes
from fold import score, split
import shells
import unmatched

FEE = 64


def shortage(costs, fee=FEE):
    """Maximum sum over disjoint intervals after charging each one a fee."""
    best, active = 0, -fee
    for v in costs:
        active = max(active, best-fee)+v
        best = max(best, active)
    return best


def counters(flags):
    marked = [i >= 2 and flags.startswith('00200', i-2) for i in range(len(flags))]
    third = [i >= 2 and flags.startswith('000', i-2) and (i == 2 or flags[i-3] != '0')
             for i in range(len(flags))]
    later = [i >= 3 and flags.startswith('0000', i-3) for i in range(len(flags))]
    return marked, third, later


def defects(word):
    flags = ''.join(str(min(2, n)) for n in split(word)[1])
    marks, a, b = counters(flags)
    unmarked = unmatched.defects(word)-sum(marks)
    return unmarked+max(shortage(m-r for m, r in zip(marks, resources))
                        for resources in (a, b))


def new_class(word):
    h = word.count('H')
    if not h:
        return False
    budget = 1+h//h.bit_length()
    excess = shortage((11 if k else -9 for k in split(word)[1]), 20*FEE)
    return defects(word) <= budget and excess <= 20*budget


def structural(word):
    return unmatched.new_class(word) or new_class(word)


def covered(word):
    return structural(word) or clean_cone.old.covered(word)


def fast(word):
    return clean_cone.compete(word, structural)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
