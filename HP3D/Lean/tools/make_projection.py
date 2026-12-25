"""Bit switches and arc columns for the pre-memory quotient. Lean checks the result."""
from collections import defaultdict

import fourth_run_profile
from make_history import OUT, pack
import window_sheet


def benes(perm):
    """For each output choose its input. Recursively split into two permutations."""
    n = len(perm)
    if n == 2:
        return [(1, [0] if perm[0] else [])]
    inv = [0] * n
    for i, k in enumerate(perm):
        inv[k] = i
    color = [-1] * n
    for i in range(n):
        if color[i] != -1:
            continue
        color[i] = 0
        q = [i]
        while q:
            u = q.pop()
            for v in (u ^ 1, inv[perm[u] ^ 1]):
                if color[v] == -1:
                    color[v] = 1-color[u]
                    q.append(v)
                else:
                    assert color[v] != color[u]
    first = [i for i in range(0, n, 2) if color[i]]
    last = [i for i in range(0, n, 2) if color[inv[i]]]
    sub = [benes([perm[i]//2 for i in range(n) if color[i] == k]) for k in (0, 1)]
    core = [(2*s, [2*i for i in a]+[2*i+1 for i in b])
            for (s, a), (_, b) in zip(*sub, strict=True)]
    return [(1, first), *core, (1, last)]


def route(ids):
    """First produce each requested multiplicity in sorted order, then permute."""
    n = 1 << (len(ids)-1).bit_length()
    order = sorted(range(len(ids)), key=ids.__getitem__)
    inv = [0]*len(ids) + list(range(len(ids), n))
    for j, i in enumerate(order):
        inv[i] = j
    switches = []
    for s, flips in benes(inv):
        mask = sum(1 << i for i in flips)
        if mask:
            switches.append((s, mask, mask))
    dist = [k-ids[i] for k, i in enumerate(order)]
    assert min(dist) == 0 and all(a <= b for a, b in zip(dist, dist[1:]))
    for k in range(max(dist).bit_length()):
        s = 1 << k
        sources = {i-d%s-s for i, d in enumerate(dist) if d & s}
        switches.append((s, 0, sum(1 << i for i in sources)))
    for i, want in enumerate(ids):
        j = i
        for s, hi, lo in switches:
            if (hi >> j) & 1:
                j += s
            elif j >= s and (lo >> (j-s)) & 1:
                j -= s
        assert j == want
    return switches


def lean_switches(switches):
    return ",\n  ".join(f"⟨{s}, {hex(h)}, {hex(l)}⟩" for s, h, l in switches)


def lean_table(cols, width):
    groups = defaultdict(int)
    for k, bits in cols.items():
        assert 0 <= bits < 1 << width
        groups[k//16] |= bits << (width*(k%16))
    return "\n".join(f"  | {j} => {hex(u)}" for j, u in sorted(groups.items()))


def main():
    large, colors, short, _ = fourth_run_profile.graph(True)
    assert len(short) == 1872 and len(set(colors.values())) == 535
    lookup = {row: j for j, row in enumerate(short)}
    ids = [lookup[colors[u], colors[v], r] for u, v, r in large]
    assert [u + v[-1:] for u, v, _ in large] == window_sheet.windows()
    switches = route(ids)
    print(len(switches), "stages")
    cols = {j: int(pack(row), 16) for j, row in enumerate(zip(*(r for _, _, r in short))) if any(row)}
    for side in (0, 1):
        for i in range(10):
            cols[800+10*side+i] = int(pack((e[side] >> i) & 1 for e in short), 16)
    text = """module

public import HP3D.BitNetwork

/-! Candidate bit circuit and arc columns, from tools/make_projection.py. -/
@[expose] public section
namespace HP3D.Profile.Local.Batch.Quotient

def circuit : Net.Network := [
  """ + lean_switches(switches) + """]

def blocks : ℕ → ℕ
""" + lean_table(cols, len(short)) + """
  | _ => 0

def width := 1872
def field (j : ℕ) := (blocks (j/16) >>> (width*(j%16))) % 2^width

end HP3D.Profile.Local.Batch.Quotient
"""
    (OUT / "ProjectionData.lean").write_text(text)


if __name__ == "__main__":
    main()
