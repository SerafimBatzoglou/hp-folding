"""Verify the additional bands above SHORT_SHIFT. See UPPER_PRICES.md."""
from pathlib import Path
import group_prices as group
import pattern_pairs as pairs
import zero_match as zm

if not __debug__:
    raise RuntimeError('Enable assertions')

PRICES = Path(__file__).with_name('upper_prices_table.txt')
FILE = PRICES.with_name('upper_prices_weights.txt')
BANDS = zm.BANDS[-1:]


def read():
    info = pairs.prices(PRICES)
    tables = group.read(FILE)
    assert set(info) == set(k[0] for k in tables) == set(BANDS)
    data = {}
    for band in BANDS:
        cert = {key: z for key, z in tables.items() if key[0] == band}
        u = sorted({0, pairs.HIGH, *(x for key in cert for x in key[3:])})
        for a, b in zip(u, u[1:]):
            end = pairs.LOW
            for _, c, d, i, j in sorted(cert):
                if i <= a and b <= j and c <= end:
                    end = max(end, d)
            assert end == pairs.HIGH, (band, a, b)
        data[band] = info[band], cert
    return data


def tests(band, table, blocks):
    for key, cert in blocks.items():
        yield from group.comparison(key, table, cert)
    yield from pairs.payments(band, table)


if __name__ == '__main__':
    for band, (table, blocks) in read().items():
        pairs.verify(tests(band, table, blocks))
