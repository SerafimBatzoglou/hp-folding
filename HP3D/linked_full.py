"""Linked matches at all positive-gap frequencies. See LINKED_FULL.md."""
import buffered_matches
from buffered_matches import shortage, FEE
import clean_cone
from clean_cone import RATIO, upper, passes
from fold import score, split
import linked_matches
import shells
import unmatched


def clipped(s, marks):
    """Signed excess of the streak offer with F set to t-v, in units of 1/(128*5876)."""
    for i, (digit, v) in enumerate(zip(s, marks, strict=True)):
        g, long = digit != '0', digit == '2'
        r = int(g and i > 0 and s[i-1] == '0')
        t = int(r and i > 1 and s[i-2] == '0')
        u = 5876*5-2938*g-4407*(r+long)-(57*long-69*r-12*g)
        yield 5876*(543*(1-g)+285*r-223*t+208*v)-96*u


def accepts(s, matching, budget):
    marks, links, starts, third, later, consecutive, _ = linked_matches.labels(s)
    if matching-sum(marks) > budget:
        return False
    def deficit(resource):
        return shortage(x-y for x, y in zip(marks, resource))
    if max(deficit(third), deficit(later)) > budget:
        return False
    scale = 128*5876
    if (deficit(consecutive) > budget
            and shortage(clipped(s, marks), FEE*scale) > scale*budget):
        return False
    if shortage(2*c-l for c, l in zip(starts, links)) <= budget:
        return True
    pairs = [int(s.startswith('22', i)) for i in range(len(s))]
    quads = [int(s.startswith('2222', i)) for i in range(len(s))]
    if shortage(2*k-p for k, p in zip(quads, pairs)) <= budget:
        return True
    return (shortage(3*c-2*l for c, l in zip(starts, links)) <= budget
            and shortage(4*k-3*p for k, p in zip(quads, pairs)) <= budget)


def structural(word):
    h = word.count('H')
    if not h:
        return False
    budget = 1+h//h.bit_length()
    if buffered_matches.defects(word) <= budget:
        return True
    flags = ''.join(str(min(k, 2)) for k in split(word)[1])
    return accepts(flags, unmatched.defects(word), budget)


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
