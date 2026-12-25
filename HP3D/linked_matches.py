"""Allow chains of long gaps separated by one zero. See LINKED_MATCHES.md."""
import re

import buffered_matches as earlier
from buffered_matches import RATIO, upper, passes, shortage, FEE
import clean_cone
from fold import score, split
import shells
import unmatched


def runs(s):
    """Indices of 2's in complete eligible components 0(20)^k between zeros."""
    for a in re.finditer(r'(?<=0)0(?:20)+(?=0)', s):
        yield range(a.start()+1, a.end(), 2)


def labels(s):
    n = len(s)
    marks, links, starts = ([0]*n for _ in range(3))
    squares = 0
    for r in runs(s):
        squares += len(r)**2
        for i in r:
            marks[i] = 1
            links[i] = int(i != r[0])
        if len(r) > 1:
            starts[r[1]] = 1

    _, third, later = earlier.counters(s)
    consecutive = [0]*n
    prev = False
    for a in re.finditer('0+', s):
        long = len(a.group()) >= 2
        if long and prev:
            consecutive[a.start()+1] = 1
        prev = long
    return marks, links, starts, third, later, consecutive, squares


def accepts(s, matching, budget):
    marks, links, starts, third, later, consecutive, squares = labels(s)
    if squares > 64*(len(s)+1) or matching-sum(marks) > budget:
        return False
    if shortage((11 if c != '0' else -9 for c in s), 20*FEE) > 20*budget:
        return False
    for resource in (third, later, consecutive):
        if shortage(x-y for x, y in zip(marks, resource)) > budget:
            return False
    pairs = [int(s.startswith('22', i)) for i in range(len(s))]
    quads = [int(s.startswith('2222', i)) for i in range(len(s))]
    for d in range(1, 6):
        if (shortage(d*c-l for c, l in zip(starts, links)) <= budget
                and shortage(5*k-d*p for k, p in zip(quads, pairs)) <= budget):
            return True
    return False


def new_class(word):
    h = word.count('H')
    if not h:
        return False
    flags = ''.join(str(min(k, 2)) for k in split(word)[1])
    return accepts(flags, unmatched.defects(word), 1+h//h.bit_length())


def structural(word):
    return earlier.structural(word) or new_class(word)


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
