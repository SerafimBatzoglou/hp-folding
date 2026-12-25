"""Three quarters for mixtures of periodic pieces with local changes."""

from fractions import Fraction as F
from pathlib import Path

import cycle_test
import flag_cycles
from fold import score, split
import guarded
from overlap import passes
import shells
import strip_gate
import strip_machine

DEN = 2000
ROWS = tuple(tuple(map(int, line.split())) for line in
             Path(__file__).with_name('edit_rows.txt').read_text().splitlines())
RELAXED = tuple((k*DEN, a*DEN+k, b*DEN, c*DEN, d*DEN) for k, a, b, c, d in ROWS)


def rational_rows():
    return tuple((k, a+F(k, DEN), b, c, d) for k, a, b, c, d in ROWS)


def slack(flags):
    """Exact least unrelaxed slack per H on a period, in contact units."""
    w = ''.join(map(str, flags))
    if not w or set(w)-{'0', '1'}:
        raise ValueError('Expected a nonempty binary word')
    n, g = len(w), w.count('1')
    r = (w+w[0]).count('01')
    t = sum((w*3).startswith('111', i) for i in range(n))
    mean = (strip_machine.cycle(w)[0]+strip_machine.cycle(w[::-1])[0])/2
    return min((k*mean+a*n+b*g+c*r+d*t)/(k*n) for k, a, b, c, d in ROWS)


def noise(flags, template):
    """Aligned periodic template. Return count of edits and maximum interval excess.

    The excess is measured in units of 1 / (112 * DEN) of a change.
    """
    if not template or any(x not in (0, 1) for x in template):
        raise ValueError('Expected a nonempty binary template')
    edits = high = current = 0
    for j, x in enumerate(flags):
        if x not in (0, 1):
            raise ValueError('Expected binary flags')
        edited = x != template[j % len(template)]
        edits += edited
        current = max(0, current+112*DEN*edited-1)
        high = max(high, current)
    return edits, high


def piece(flags, template, *, single=False):
    """Sufficient length and edit tests. Assumes a template of nonnegative slack.

    Use single=True for one piece constituting the entire flag list.
    """
    p = len(template)
    edits, peak = noise(flags, template)
    return (p <= 250 and peak <= 500*112*DEN and
            (single or len(flags) >= DEN*(409+13*p+112*edits)))


def deficit(flags):
    return cycle_test.deficit(flags, additional=(RELAXED,))


def new_class(word):
    flags = [int(g > 0) for g in split(word)[1]]
    return 'H' in word and strip_gate.qualifies(flags, deficit)


def covered(word):
    return flag_cycles.covered(word) or new_class(word)


fast = cycle_test.fast


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
