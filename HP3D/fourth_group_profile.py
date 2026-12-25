"""Include the fourth positive in the WINDOW_SHEET circulation."""
import window_sheet as base


# Unused coordinate of the depth-four polynomial.
K = 300
assert all(K not in factors for _, factors in base.terms())


def graph(audit=False):
    paths, _, _, original, *_ = base.graph(True)
    expanded = []
    for path, (a, b, label) in zip(paths, original):
        new = bytearray(label)
        assert not new[K]
        new[K] = not path[-1][0] and all(v[0] for v in path[-5:-1])
        expanded.append((a, b, bytes(new)))
    compact, colors = base.minimize(expanded)
    final, rename = base.remember(compact)
    if audit:
        return expanded, colors, compact, final, rename
    return final


def price(z):
    return 720*z[0]-45*z[2]-238*z[3]-167*z[K]


if __name__ == '__main__':
    large, colors, small, edges, _ = graph(True)
    for table in large, small, edges:
        print(len(set(a for a, _, _ in table)), 'vertices,', len(table), 'arcs')
