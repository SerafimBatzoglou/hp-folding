"""A sufficient test using periodic objectives in both directions."""

from pathlib import Path

import flag_cycles
from fold import score, split
import guarded
import mixed_tiles
from overlap import passes
import shells
import strip_gate
import strip_machine

ROWS = tuple(tuple(map(int, s.split())) for s in
             Path(__file__).with_name('strip_machine_rows.txt').read_text().splitlines())
# Row 9 has no positive multiplier in the rational comparison.
ACTIVE = ROWS[:9]+ROWS[10:]


def motif(flags):
    """Exact periodic test. Each row is (k, a, b, c, d) in the paper's order."""
    s = ''.join(map(str, flags))
    if not s or set(s)-{'0', '1'}:
        raise ValueError('Provide a nonempty binary word')
    n, g, r = len(s), s.count('1'), (s+s[0]).count('01')
    t = sum((s*3).startswith('111', i) for i in range(n))
    mean = (strip_machine.cycle(s)[0]+strip_machine.cycle(s[::-1])[0])/2
    return all(k*mean+a*n+b*g+c*r+d*t >= 0 for k, a, b, c, d in ACTIVE)


def deficit(flags, *, additional=()):
    triples = sum(x and y and z for x, y, z in zip(flags, flags[1:], flags[2:]))

    def extra(m, g, r, s):
        prior = max(131*m-39*s, abs(39*g-17*m), abs(39*r-6*m), 39*triples-9*m)
        for rows in (ACTIVE, *additional):
            cost = max(0, max(-((k*s+a*m+b*g+c*r+d*triples)//k)
                              for k, a, b, c, d in rows))
            prior = min(prior, cost)
        return prior

    return mixed_tiles.deficit(flags, extra=extra)


def new_class(word):
    flags = [int(g > 0) for g in split(word)[1]]
    return 'H' in word and strip_gate.qualifies(flags, deficit)


def covered(word):
    return flag_cycles.covered(word) or new_class(word)


fast = mixed_tiles.fast


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)


def three_quarters(word):
    """Always reaches 3/4. No polynomial bound. See STRIP_MACHINE Section 7."""
    path = fast(word)
    if passes(word, score(word, path), (3, 4)):
        return path
    return shells.exact(word)
