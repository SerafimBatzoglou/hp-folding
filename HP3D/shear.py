"""Universal outward ladders using individual horizontal shifts."""

from itertools import groupby


def parts(pairs):
    """Canonicalize into horizontal or two-row pieces, then split at empty rows."""
    used = set()
    pieces = []
    for a, b in pairs:
        if a in used or b in used:
            raise ValueError('Shared entrance')
        used.update((a, b))
        (x, r), (y, t) = sorted((a, b), key=lambda p: p[::-1])
        if (t-r, x-y) not in ((0, -1), (1, 0), (1, 1)):
            raise ValueError('Nonadjacent pair')
        pieces.append((r, t, x, y))
    band = []
    for r, group in groupby(sorted(pieces), lambda p: p[0]):
        if band and r > end+1:
            yield band
            band = []
        new = list(group)
        end = max(p[1] for p in new)
        band.extend(new)
    if band:
        yield band


def plan(pairs, limits=None):
    """Find compatible infinite tracks. Optionally store only requested initial depths.

    For each entrance return a list of x coordinates from depth zero outwards.
    Repeat the last entry forever when no depth limit was supplied.
    """
    paths = {}
    for band in parts(pairs):
        def order(piece):
            r, t, x, y = piece
            return 4*x+2*r if r == t else 2*(x+y)+r+t

        band.sort(key=order)
        first = min(p[0] for p in band)
        last = max(p[1] for p in band)
        later = [None]*len(band)
        for r, t, x, y in band:
            paths[x, r] = []
            paths[y, t] = []
        for s in range(last, first-1, -1):
            free = {}
            for i, (r, t, x, y) in enumerate(band):
                if r > s:
                    continue
                here = [(x, r, 0)]
                if t <= s:
                    here.append((y, t, int(r == t)))
                pos = x+r-s
                if later[i] is not None:
                    pos = max(pos, later[i])
                for orig, row, offset in here:
                    pos = max(pos, orig+row-s-offset, free.get(row, pos)-offset)
                if later[i] is not None:
                    assert pos <= later[i]+1
                later[i] = pos
                for orig, row, offset in here:
                    if pos+offset > orig:
                        return None
                    free[row] = pos+offset+1
                    if limits is None or s-row <= limits[orig, row]:
                        paths[orig, row].append(pos+offset)
        for r, t, x, y in band:
            paths[x, r].reverse()
            paths[y, t].reverse()
    return paths


def at(paths, p, j):
    xs = paths[p]
    return xs[min(j, len(xs)-1)], p[1], j


def ladder(paths, a, b, m):
    """A whole path with endpoints a,b at height zero."""
    if m < 2:
        raise ValueError('A pair needs two sites')
    k = m//2
    track = [at(paths, a, j) for j in range(k)]
    if m%2:
        # Both sites of a horizontal pair use the same shift. A transverse
        # pair uses the image of its lower endpoint.
        if a[1] == b[1]:
            crown = max(a, b) if at(paths, a, k)[0] < track[-1][0] else min(a, b)
        else:
            crown = min((a, b), key=lambda p: p[1])
        track.append(at(paths, crown, k))
    track.extend(at(paths, b, j) for j in range(k-1, -1, -1))
    return track


def route(data):
    data = list(data)
    limits = {p: m//2 for a, b, m in data for p in (a, b)}
    paths = plan(((a, b) for a, b, _ in data), limits)
    if paths is None:
        return None
    return [ladder(paths, a, b, m) for a, b, m in data]
