"""First-order prices depending on the common fourteen features."""
from fractions import Fraction as Q
from pathlib import Path
import pattern_pairs as base

FILE = Path(__file__).with_name('variable_prices_table.txt')
BAND = Q(7, 20), Q(2, 5)


def read():
    data = base.prices(FILE, isolated=True, affine=True)
    assert tuple(data) == (BAND,)
    return data[BAND]


if __name__ == '__main__':
    base.verify(base.payments(BAND, read()))
