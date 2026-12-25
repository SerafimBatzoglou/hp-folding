"""Produce arc potentials for the two orders of MERGE_CUBIC (2)."""
from compact_counts import DIR, render


def make(i, j, name, dependency):
    n, m, u, w = i+29, j+29, i+61, j+61
    loss = [(1, i+27), (-1, 2), (-1, 4), (1, 3)]
    rows = {
        "unpaired": [(1, u), (-1, n), (1, m)],
        "runs": [(1, 3), (-1, u)],
        "twice": [(2, m), (-1, n)],
        "forward": loss + [(-1, n), (1, m)],
        "reverse": loss + [(1, n), (-1, m)],
        "combined": [(1, i+27), (-1, 2), (1, 3), (-1, u), (-1, w)],
        "matched": [(1, i+39), (1, i+40), (1, w), (-1, 4)],
        "separated": [(1, i+33), (2, 2), (2, 4), (-1, i+27), (-1, 0)],
        "outside": [(1, i+43), (-1, 2), (1, 3), (1, n)],
        "single": [(1, i+66), (-1, 2), (1, 1), (1, 4), (1, n), (-1, u)],
        "ending": [(1, i+67), (-1, n), (1, u)],
        "available": [(1, i+68), (1, 1), (-1, 0)],
    }
    body = render(name, f"Merge counts from scan {i}.", dependency, rows)
    body = body.replace("compact_counts.py", "compact_merge_counts.py")
    body = body.replace("18000000", "30000000")
    (DIR / f"Compact{name}.lean").write_text(body)


if __name__ == "__main__":
    make(0, 286, "MergeForward", "Residual")
    make(286, 0, "MergeReverse", "MergeForward")
