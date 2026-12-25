"""Separate coefficient audit for the first part of the sheet polynomial.

Run with PYTHONPATH=. python3 Lean/tools/check_sheet_base.py from HP3D.
The Lean proof does not read this program or any of its output.
"""
from collections import Counter

import cascade
import endcap
import exchange
import even_streaks
import forced
import runtrade
import shifted_bypass
import span


def original(w, t, n):
    for c, event in span.terms(w, t, n):
        if not (c == -5 and event[0][1] in endcap.WHOLE):
            yield c, event


def from_prices():
    """Expand repairPrice at two faces and both scan parities."""
    for i in (0, 1):
        def row(mask, delta=0):
            return ((i + delta) % 2, mask)

        # Pair provision. Single D = D minus D followed by a long.
        yield -14, (row(0), row(1, 1))
        yield -4, (row(4), row(1, 1))
        yield 9, (row(2), row(3, 1))
        yield 9, (row(5), row(7, 1))
        yield 5, (row(6), row(7, 1))

        for a, b in ((5, 5), (6, 6), (6, 5), (18, 18)):
            yield 2, (row(a), row(b, 1), row(8))
        for j in (0, 0, 1):
            yield 1, (row(5), row(8, 1), row(5, j), row(8, j+1))

        # Mask for source, source with single successor, middle, guard.
        for a, single, b, c in ((5, 6, 5, 9), (5, 6, 15, 17),
                                (5, 6, 16, 17), (6, 6, 18, 19)):
            p = row(a), row(b, 1), row(c)
            q = row(single), row(b, 1), row(c)
            yield 9 - 2 * (a == 6), p
            yield 5, q
            yield -4, p + (row(5, 1),)
            yield -2, q + (row(5, 1),)
            for j in (0, 0, 1):
                yield -2, p + (row(5, j), row(1, j+1))


def with_forced(w, t, n):
    for c, event in forced.terms(w, t, n):
        if not (c == -5 and event[0][1] in endcap.WHOLE):
            yield c, event


def extra():
    """Additional signed coefficients doubled to keep half-payments integral."""
    for i in (0, 1):
        j = 1-i
        yield 2, ((i, 27), (j, 27), (i, 32))
        yield 2, ((i, 27), (j, 28), (i, 19))
        yield 4, ((i, 5), (j, 30), (i, 1))
        yield 4, ((i, 5), (j, 31), (i, 7))

        def labels(k):
            return [((k, a), (1-k, b)) for a, b in ((29, 7), (27, 33), (5, 19))]

        a, b, c = labels(i)
        for item in (a, b, c):
            yield 2, a + item
            yield 1, b + item
        yield 2, c + a
        yield 2, c + b
        other_a, _, other_c = labels(j)
        yield 2, a + other_a
        yield 2, a + other_c
        yield 2, c + other_a


def through_endcap():
    yield from extra()
    for i in (0, 1):
        for a, w in ((36, 5), (37, 9)):
            for b, c in ((5, 9), (15, 17), (16, 17)):
                yield 2*w, ((i, a), (1-i, b), (i, c))
        yield 10, ((i, 36), (1-i, 18), (i, 19))


def without_swaps(w, t, n):
    for c, event in exchange.terms(w, t, n):
        if not (c == -4 and event[1][1] in (38, 39, 42, 43)):
            yield c, event


def through_zero():
    yield from through_endcap()
    for i in (0, 1):
        yield 18, ((i, 2), (1-i, 40), (i, 17))
        yield 10, ((i, 10), (1-i, 41))


def through_exchange():
    yield from through_zero()
    for i in (0, 1):
        j = 1-i
        yield 8, ((i, 27), (j, 38))
        yield 8, ((i, 27), (j, 39), (i, 17))
        yield 8, ((i, 37), (j, 42), (j, 44))
        yield 8, ((i, 37), (j, 43), (i, 17), (j, 44))


def through_runtrade():
    yield from through_exchange()
    for i in (0, 1):
        yield 10, ((i, 12), (1-i, 28), (i, 9))
        yield 10, ((i, 20), (1-i, 45))


def without_transfers(w, t, n):
    yield from runtrade.terms(w, t, n)
    for (_, _, _, depth), event in cascade.events(w, t, n):
        if depth == 0:
            yield -5, event


def through_isolated():
    yield from through_runtrade()
    for i in (0, 1):
        for late in (0, 1):
            for inside in (0, 1):
                k = 2*late+inside
                for probe in (0, 1, 2):
                    if (k == 0 and probe == 0) or (late and probe == 1):
                        continue
                    term = ((i, 46+k), (1-i, 50+3*k+probe))
                    if probe:
                        term += ((i, 1 if probe == 1 else 62),)
                    yield 10, term


def isolated_and_even(w, t, n):
    yield from without_transfers(w, t, n)
    for (_, _, _, k), event in even_streaks.events(w, t, n):
        if k in (2, 4):
            yield -5, event


def with_even():
    yield from through_isolated()
    for i in (0, 1):
        for b in (0, 1):
            for kind in range(5):
                for internal in (0, 1):
                    if not b and kind < 3 or b and not kind and not internal:
                        continue
                    idx = 158+16*b+internal
                    src = idx+2*(0, 0, 1, 2, 2)[kind]
                    term = ((i, src), (1-i, idx+6+2*kind))
                    if kind in (1, 4):
                        term += ((i, 1 if kind == 1 else 9),)
                    yield 10, term


def with_relays(w, t, n):
    yield from isolated_and_even(w, t, n)
    for (_, _, _, depth), event in cascade.events(w, t, n):
        if 2 <= depth <= 4:
            yield -5, event


def transfer_terms():
    yield from with_even()
    for i in (0, 1):
        for k in (63, 66, 69):
            yield 10, ((i, k), (1-i, k+1), (i, k+2))


def with_shifts(w, t, n):
    yield from with_relays(w, t, n)
    for c, keys in shifted_bypass.terms(w, t, n):
        if 288 <= keys[0][1] < 306:
            yield c, keys


def shift_terms():
    yield from transfer_terms()
    for i in (0, 1):
        for k in (288, 294, 300):
            for d in (0, 1):
                req = ((i, k+d), (1-i, k+2+d))
                event = req+((1-i, k+4),)
                yield 12, event
                yield 4, req+((1-i, k+5),)
                yield 4, event+((i, 287),)
                yield 4, event+((1-i, 286),)


def verify(generator, additional=()):
    want = {keys: -c for c, keys in cascade.bulk(generator)}
    got = Counter()
    for c, keys in from_prices():
        got[tuple(sorted(keys))] += 2*c
    for c, keys in additional:
        got[tuple(sorted(keys))] += c
    got = {k: v for k, v in got.items() if v}
    if want != got:
        raise AssertionError([(k, want.get(k), got.get(k))
                              for k in want.keys() | got.keys() if want.get(k) != got.get(k)])
    print(f"{len(want)} signed monomials agree, maximum degree {max(map(len, want))}")


if __name__ == "__main__":
    verify(original)
    verify(with_forced, extra())
    verify(endcap.terms, through_endcap())
    verify(without_swaps, through_zero())
    verify(exchange.terms, through_exchange())
    verify(runtrade.terms, through_runtrade())
    verify(without_transfers, through_isolated())
    verify(isolated_and_even, with_even())
    verify(with_relays, transfer_terms())
    verify(with_shifts, shift_terms())
