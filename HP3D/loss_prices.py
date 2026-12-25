"""Certify intervals in the mean number of lost starts. See LOSS_PRICES.md."""
from fractions import Fraction as Q
from pathlib import Path
import group_prices as alg
import variable_prices as vp

FILE = Path(__file__).with_name('loss_prices_weights.txt')
CUT = Q(3, 200)


def read():
    table = vp.read()
    table['axis'] = 2
    data = alg.read(FILE, isolated=True)
    expected = {(vp.BAND, Q(1, 200), Q(1, 20), a, b)
                for a, b in [(0, CUT), (CUT, Q(1, 20))]}
    assert set(data) == expected
    return table, data


if __name__ == '__main__':
    info, certs = read()
    for key, cert in certs.items():
        alg.pp.verify(alg.comparison(key, info, cert))
