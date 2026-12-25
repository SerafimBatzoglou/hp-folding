"""Generate all Lean data for offer 35. Run with PYTHONPATH=. from HP3D.
The C++ search proposes witnesses. Only Lean proves the assertions about them.
"""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import joint_prefix


def encode(inp, trees):
    from joint_prefix import EXTENDED as ids

    it = iter(map(int, inp.split()))
    for _ in range(2):
        for _ in range(6 * next(it)):
            next(it)
    K = []
    W = []
    M = []
    for j in range(175):
        K.append(next(it))
        W.append(next(it))
        M.append(set(next(it) for _ in range(next(it))))
    cost = [[[next(it) for i in ids] for j in ids] for _ in range(3)]

    def index(x):
        p, j = divmod(x, 175)
        return 723 * p + ids[j]

    D = {}
    T = {}
    for line in trees.splitlines():
        v, *lists = line.split()
        q = []
        net = 0
        for a, ls in enumerate(lists):
            b, *r = map(int, ls.split(","))
            u = a % 3
            path = []
            for z, x in enumerate(r):
                p, j = divmod(x, 175)
                k = K[j]
                w = max(0, 3 - u)
                bits = int(("000" + v)[u : u + k - 1][::-1], 2)
                assert all(bits + i in M[j] for i in range(1 << min(w, k - 1)))
                mask = 4 * bits + w
                pos = (W[j] - 1) * p
                # Use growth-allowed entry only to isolate a row's own price.
                # Its actual entrance must still satisfy the ordinary width test.
                base = cost[2 if p else 0][j][0]
                pay = k + base
                if z + 1 < len(r):
                    y = r[z + 1]
                    l = y % 175
                    nxt = 4 + index(y)
                    assert cost[1 - p][l][j] >= 0
                    pay += cost[1 - p][l][j] - cost[0 if p else 2][l][0]
                else:
                    nxt = 2 * (1 - p)
                assert 0 < pay <= 127 and nxt < 2048
                net += 480 * pay - 1760 * k
                d = (
                    index(x)
                    + 2048 * (k - 1)
                    + (mask << 16)
                    + (pos << 41)
                    + (pay << 43)
                    + (nxt << 50)
                )
                path.append(D.setdefault(d, len(D)))
                u += k
            assert u == len(v) + b % 3
            q.append((b, path))
        assert sorted(b for b, _ in q) == list(range(6))
        assert net >= 48 * (45 * len(v) - 51 * v.count("1") - 157 * v.count("01"))
        T[v] = q
    return list(D), T


def module(name, imp, desc, body):
    return """module

public import HP3D.%s

/-! %s -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

%s
end HP3D.Profile.Runs.Strip.Detour.Library.Refined
""" % (
        imp,
        desc,
        body,
    )


def chunks(d):
    bits = "0x" + "".join(f"{x:016x}" for x in reversed(d))
    step = 384
    prev = "RefinedBook"
    for start in range(0, len(d), step):
        m = min(len(d) - start, step)
        name = f"RefinedData{start//step:02d}"
        code = f"def book : ℕ := {bits}\n\n" if not start else ""
        code += f"theorem part{start} : Valid book {start} {m} := verify (by decide +kernel)\n"
        if start:
            code += f"\ntheorem through{start+m} : Valid book 0 {start+m} :=\n  merge through{start} part{start} rfl\n"
        else:
            code += f"\ntheorem through{m} : Valid book 0 {m} := part0\n"
        yield name, module(
            name,
            prev,
            "REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries.",
            code,
        )
        prev = name


def tree(paths, v=""):
    if v in paths:

        def line(b, l):
            return f"({b},[" + ",".join(map(str, l)) + "])"

        return ".leaf [" + ",".join(line(b, l) for b, l in paths[v]) + "]"
    assert len(v) < 96
    return ".split (" + tree(paths, v + "0") + ")\n    (" + tree(paths, v + "1") + ")"


def groups(paths, per=128):
    def visit(v):
        if v in paths:
            return (1, None, None)
        a = visit(v + "0")
        b = visit(v + "1")
        return (a[0] + b[0], a, b)

    batches = []
    acc = []
    size = 0
    joins = []

    def scatter(v, t):
        nonlocal size, acc
        if t[0] <= per:
            if size + t[0] > per:
                batches.append(acc)
                acc = []
                size = 0
            acc.append(v)
            size += t[0]
            if size == per:
                batches.append(acc)
                acc = []
                size = 0
        else:
            scatter(v + "0", t[1])
            scatter(v + "1", t[2])
            joins.append(v)

    scatter("", visit(""))
    if acc:
        batches.append(acc)
    return batches, joins


def vid(v):
    return "v" + str(int("1" + v, 2))


def flag(v):
    return "[" + ",".join("true" if x == "1" else "false" for x in v) + "]"


def packet(paths, block):
    out = []
    for v in block:
        num = vid(v)
        out.append(f"def {num} : Six.Fork :=\n  " + tree(paths, v) + "\n")
        out.append(
            f"theorem ok_{num} (h : Valid book 0 5392) : Covers {flag(v)} :=\n  sound h (p:={num}) (by decide +kernel)\n"
        )
    return "\n".join(out)


def certificates(paths):
    batches, joins = groups(paths)
    prev = "RefinedTree\npublic import HP3D.RefinedData00"
    for j in range(0, len(batches), 2):
        name = f"RefinedStops{j//2:02d}"
        body = "\n".join(packet(paths, b) for b in batches[j : j + 2])
        yield name, module(
            name,
            prev,
            "A block of the prefix tree for offer 35. Generated by Lean/tools/strip_refined.py.",
            body,
        )
        prev = name
    results = []
    for v in joins:
        results.append(
            f'theorem ok_{vid(v)} (h : Valid book 0 5392) : Covers {flag(v)} :=\n  Covers.fork (by decide) (ok_{vid(v+"0")} h) (ok_{vid(v+"1")} h)\n'
        )
    yield "RefinedProof", module(
        "RefinedProof",
        prev + "\npublic import HP3D.RefinedData14",
        "Combine the verified subtrees and apply the valid dictionary to all their leaves.",
        "\n".join(results)
        + "\ntheorem paid : Affine.Paid 35 := (empty (ok_v1 through5392)).paid\n",
    )


def main():
    root = Path(__file__).resolve().parents[2]
    code = Path(__file__).with_suffix(".cpp")
    (root / ".scratch").mkdir(exist_ok=True)
    raw = "\n".join(joint_prefix.forward(joint_prefix.EXTENDED, steep=True)) + "\n"
    with TemporaryDirectory(dir=root / ".scratch") as tmp:
        exe = Path(tmp) / "finder"
        run(["clang++", "-O3", "-std=c++17", code, "-o", exe], check=True)
        text = run([exe], input=raw, stdout=-1, text=True, check=True).stdout
    d, t = encode(raw, text)
    assert len(d) == 5392 and len(t) == 14812
    assert max(map(len, t)) == 92
    assert sum(len(l) for R in t.values() for b, l in R) == 599202
    for name, output in [*chunks(d), *certificates(t)]:
        path = root / "Lean" / "HP3D" / (name + ".lean")
        if not path.exists() or output != path.read_text():
            path.write_text(output)
            print("Wrote", path.name)
    print(len(t), "leaves and", len(d), "instructions")


if __name__ == "__main__":
    main()
