
"""Global group-count tests with no spacing restriction. See WIDE.md."""
import contour
from fold import score
import joint
import overlap
import retained
from shelf import stats

# Credit per zero, maximum group penalty, terminal price loss.
RATES = ((174, 357, 1186), (176, 415, 1217), (178, 481, 1288),
         (180, 558, 1336), (183, 734, 1526), (185, 918, 1737))


def charge(a, c, z):
    """A fresh cut is allowed after five zeros, otherwise merge."""
    merge = a*z-176*(z//2)-27
    return min(c, merge) if z >= 5 else merge


def margins(word):
    """Return (asymptotic margin times 100, finite margin) in units of 1/48."""
    runs, tail, ell = retained.groups(word)
    g = sum(u for z, u in runs)
    zeros = sum(z for z, u in runs)+tail
    h = 1+zeros+g
    # Rounded up. If the three OVERLAP tests fail, 100*ell is at least this large.
    floor = max(31*g, 45*g-11*h//2, 50*g-8*h)
    for a, c, end in RATES:
        loss = c if runs else 0
        loss += sum(charge(a, c, z) for z, u in runs[1:])
        bonus = (a-180)*zeros+14*g-loss
        pad = 304 if runs and runs[0][0] < 5 else 0
        if tail:
            pad += 104*((6+max(5-tail, 0)+2)//3)
        yield (100*(bonus+a-180)+27*max(100*ell, floor),
               bonus+27*ell-5676-end-48*pad)


def finite(word):
    """Test for three quarters from the retained strip at the given length."""
    return word.count('H') >= 273 and any(v >= 0 for _, v in margins(word))


def new_class(word):
    h, g, r, _ = stats(word)
    if 117*r <= h or 25*r <= g:
        return True
    return any(10*v >= h for v, _ in margins(word))


def covered(word):
    return new_class(word) or finite(word) or joint.covered(word)


direct = retained.direct


def fast(word):
    """Previous portfolio with the strip and contour available for the new tests."""
    path = joint.fast(word)
    if overlap.passes(word, score(word, path), (3, 4)):
        return path
    h, g, r, _ = stats(word)
    if h >= 273 and (new_class(word) or finite(word)):
        if 117*r <= h and 250*g <= 41*h:
            path = max((path, contour.direct(word)), key=lambda p: score(word, p))
        if not overlap.passes(word, score(word, path), (3, 4)):
            path = max((path, direct(word)), key=lambda p: score(word, p))
    return path


def solve(word):
    """At all lengths, with the potentially prohibitive bounded-H exact search."""
    path = fast(word)
    ratio = (3, 4) if covered(word) else (7403, 10000)
    if overlap.passes(word, score(word, path), ratio):
        return path
    return overlap.shells.exact(word)
