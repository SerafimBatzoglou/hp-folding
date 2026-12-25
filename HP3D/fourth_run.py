"""Count H runs of length at least four. See FOURTH_RUN.md."""
from re import finditer
import sys

from availability_gain import RATIO, block, passes, stats, streaks, upper
import flag_cycles
from fold import score
import fourth_group as old
from halo import allowance
import shells

# p, alpha, rho, mu, beta, eta in units of 1/100000.
WEIGHTS = 'fourth_run_weights.txt'
LINES = (
    (463553, 404480, -8280, 336590, 13220, 534320),
    (460402, 408210, -16330, 226420, 34410, 274020),
    (464283, 398890, -6040, 363120, 6300, 729270),
    (466081, 384940, -4650, 375510, 0, 1406860),
    (465820, 375000, -5210, 364440, 0, 1800000),
    (453687, 412310, -34230, -19900, 81770, -141300),
    (453019, 412260, -29360, -18220, 62910, -188070),
    (464126, 404190, -6830, 354680, 10350, 578720),
    (465356, 399990, -3750, 392390, 0, 779200),
    (456380, 403110, 79360, 225990, 0, 508020),
    (443712, 413130, 158750, -72620, 0, -76830),
)


def estimates(word):
    h, g, r, ell = stats(word)
    t = sum(1 for _ in finditer('HHH+', word))
    longer = sum(1 for _ in finditer('HHHH+', word))
    f = streaks(word)
    target = 187500*(20*h-2*g-3*(r+ell)-allowance(g, r, ell))
    return [10*(p*h-alpha*(g+r)+rho*r-mu*t+beta*f-eta*longer)-h-target
            for p, alpha, rho, mu, beta, eta in LINES]


def new_class(word):
    return 'H' in word and max(estimates(word)) >= 0


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    path = old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)) or not new_class(word):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)


if __name__ == '__main__':
    if sys.argv[1:] == ['replay']:
        import availability_replay
        availability_replay.replay(LINES, WEIGHTS)
    elif sys.argv[1:] == ['forward']:
        import availability
        availability.check(LINES, WEIGHTS)
    else:
        raise SystemExit("Choose forward or replay")
