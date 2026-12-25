"""Arbitrary mixtures of two five-long runs and independently chosen spacings."""

import cascade
import group_strip
import shells
from fold import score, split
from overlap import passes

UNITS = (('101222221010010122222101', 17, 70),
         ('201222221010010122222101', 18, 71),
         ('201222221010010122222102', 20, 72))


def sequence(types):
    """An arbitrary prefix and suffix of at most 110 gaps each."""
    reachable = bytearray(len(types)+1)
    for j, kind in enumerate(types):
        if kind == '0' or (j > 110 and not reachable[j]):
            continue
        for body, low, high in UNITS:
            if types.startswith((body, body[::-1]), j):
                k = j+len(body)
                for end in range(k+1, min(k+high, len(types))+1):
                    if types[end-1] != '0':
                        break
                    if end-k >= low:
                        if len(types)-end <= 110:
                            return True
                        reachable[end] = 1
    return False


def new_class(word):
    types = ''.join(str(min(2, v)) for v in split(word)[1])
    return sequence(types) or sequence(types[::-1])


def covered(word):
    return new_class(word) or group_strip.covered(word)


def fast(word):
    """In a reversed parse each spacer belongs to the body on its right."""
    path = group_strip.fast(word)
    if passes(word, score(word, path), (3, 4)):
        return path
    types = ''.join(str(min(2, v)) for v in split(word)[1])
    if not sequence(types) and sequence(types[::-1]):
        other = cascade.fast(word[::-1])[::-1]
        if score(word, other) > score(word, path):
            return other
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, group_strip.RATIO):
        return path
    return shells.exact(word)
