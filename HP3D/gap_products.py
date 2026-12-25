"""Extend MIDDLE_GAP at both ends with nonnegative triple products."""
from fractions import Fraction as F
from pathlib import Path

import middle_gap

FILE = Path(__file__).with_name('gap_products_weights.txt')
BANDS = ((F(19, 100), F(39, 200)), (F(39, 200), F(41, 200)),
         (F(41, 200), F(23, 100)), (F(63, 200), F(13, 40)))


def read():
    assert BANDS[0][1] == BANDS[1][0] and BANDS[1][1] == BANDS[2][0]
    assert BANDS[2][1] == middle_gap.EDGES[0]
    assert BANDS[3][0] == middle_gap.EDGES[-1]
    return middle_gap.read(FILE, BANDS)


if __name__ == '__main__':
    middle_gap.verify(read())
