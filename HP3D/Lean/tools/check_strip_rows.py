"""Regression checks against the original layer, shortcut, crossing and payment
tables. They are extra checks for correspondence, outside the Lean proof.
"""

from strip_rows import ROOT, make, modules, witness
import bridge_credit
import crossing
import endpoint_bonus
import joint_prefix
import lookahead
import retained
import strip_stacks
import run_stacks

if not __debug__:
    raise RuntimeError("Enable assertions")

INNER = sum(1 << i for i in range(5 * 429) if 1 <= i % 33 <= 31 and i // 33 % 13 <= 11)
STEPS = (1, 33, 34, 428, 429, 462)


def forward(a, b):
    a &= INNER
    return sum(min(48, (a & (b >> d)).bit_count()) for d in STEPS)


def both(a, b):
    return forward(a, b) + forward(b, a)


def raised(m):
    return (m & INNER) << 462


def bars(n):
    return sum(7 << (16 + 33 * y + 429 * z) for y in (0, 1) for z in range(n + 2))


def meter(panel):
    x, y, n, e = panel
    return 11 * n + forward(e, e) + both(raised(e), bars(n))


def across(A, B):
    return forward(A[3], B[3] << (429 * A[2]))


def extra(A, B):
    x, y = A[1], B[0]

    def tip(t):
        return -1 if not t else t + 1

    assert A[2] == B[2] == 1
    pool = raised(A[3]) | (raised(B[3]) << 429) | bars(2)

    def credit(x, z):
        return both(1 << (49 + x + 429 * (z + 1)), pool)

    single = credit(tip(y), 1) if x == 0 or y < x else credit(tip(x), 0)
    last = min(credit(tip(y), int(x >= y)), credit(tip(y), 1))
    return single - 2, credit(tip(x), 0) - 1, last - 1


def masks(tags, n):
    result = set()
    for d, bs in tags:
        allowed = [0]
        for i in range(n):
            mode = (d >> (12 * i)) & 7
            assert mode in (1, 6, 7)
            if mode != 1:
                yes = [a | (1 << i) for a in allowed]
                allowed = (allowed + yes) if mode == 7 else yes
        result.update(allowed)
    return result


def check_dense(data):
    code = "\n".join(strip_stacks.module()) + "\n"
    assert (ROOT / "Lean/HP3D/StripStacks.lean").read_text() == code
    direct = list(strip_stacks.data())
    assert len(direct) == 94
    count = 0
    for p in (0, 1):
        def panel(phase, j):
            if j < 723:
                return data[723 * phase + j][0]
            return direct[47 * phase + j - 723][0]

        for j, (k, _, _, _) in enumerate(run_stacks.catalogue()):
            q = panel(p, j)
            base = meter(q) - k
            if j == 723 + 42:
                assert (k, base, across(q, panel(1 - p, j))) == (48, 85, 120)
            for growth in (False, True):
                values = run_stacks.credit(p, j, growth)
                for i in range(723 if j < 723 else 0, 770):
                    a = panel(1 - p, i)
                    val = 255 if not growth and a[1] < q[0] else base + across(a, q)
                    assert values[i] == val, (p, i, j, growth, values[i], val)
                    count += 1
    assert count == 280684
    print(len(direct), "dense orientations,", count, "additional transition tests")


def main():
    rows = list(witness())
    data = make(rows)
    for name, s in modules(data):
        assert (ROOT / f"Lean/HP3D/{name}.lean").read_text() == s, name
    print("Row sources regenerated exactly", len(rows), "paths", len(data), "batches")
    costs = endpoint_bonus.payments()
    cat = lookahead.catalogue()
    paid = 0
    choices = 0
    for p in (0, 1):
        for j, (k, words) in enumerate(retained.catalogue()):
            panel, n, _, tags = data[723 * p + j]
            assert n + 1 == k
            assert masks(tags, n) == set(words)
            choices += len(set(words))
            assert meter(panel) - k == lookahead.credit(p, j, True)[0]
            if j >= 113:
                continue
            for d, paths in tags:
                m = sum(1 << i for i in range(n) if (d >> (12 * i)) & 2)
                for i in range(n):
                    if (m >> i) & 1:
                        fields = tuple(
                            (d >> (12 * i + 3 + 3 * c)) & 7 for c in range(3)
                        )
                        assert fields == tuple(
                            v + (1 if c else 2) if v else 0
                            for c, v in enumerate(costs[j, m, i])
                        )
                        paid += 1
    assert paid == 2 * len(costs)
    print(choices, "ordinary/arch masks in both phases", paid, "payment triples")
    for i, (p, (a, b, c), h, s) in enumerate(crossing.paths()):
        t, n, _, tags = data[1446 + i]
        A, B, C = [data[723 * q + j][0] for q, j in ((p, a), (1 - p, b), (p, c))]
        assert t == (A[0], C[1], 3, A[3] | B[3] << 429 | C[3] << 858)
        assert meter(t) == meter(A) + meter(B) + meter(C) + across(A, B) + across(B, C)
        assert n + 1 == len(h)
        key = sum((v is not None) << k for k, v in enumerate(s))
        assert masks(tags, n) == {m for m in range(key + 1) if m & key == m}
    print(len(crossing.paths()), "crossings including shortcuts")
    for p in (0, 1):
        for j in range(723):
            target = lookahead.credit(p, j, True)
            q = data[723 * p + j][0]
            base = meter(q) - cat[j][0]
            for i in range(723):
                a = data[723 * (1 - p) + i][0]
                assert across(a, q) + base == target[i]
        for j in joint_prefix.EXTENDED:
            q = data[723 * p + j][0]
            for i in joint_prefix.EXTENDED:
                a = data[723 * (1 - p) + i][0]
                assert extra(a, q) == bridge_credit.bonus(p, i, j)
    print(
        2 * 723**2,
        "transition payments",
        2 * len(joint_prefix.EXTENDED) ** 2,
        "bridge triples",
    )
    check_dense(data)


if __name__ == "__main__":
    main()
