"""Generate the first mixed tables used at target 22. Run in Lean."""

from make_mixed_edges import grid as centers
from make_mixed_gaps import grid as partners

if __name__ == "__main__":
    for row in [
        [15, 24, 11, 9],
        [15, 25, 11, 6],
        [14, 25, 11, 8],
        [14, 27, 11, 7],
        [14, 28, 11, 6],
        [17, 23, 12, 9],
        [17, 26, 12, 7],
        [16, 24, 12, 9],
        [19, 25, 13, 15],
    ]:
        centers(*row)
    for row in [
        [16, 24, 12, 7, True],
        [16, 25, 12, 6, True],
        [19, 25, 13, 7, True],
        [15, 25, 11, 6],
        [17, 26, 12, 7],
        [15, 26, 11, 5],
        [14, 25, 11, 6],
    ]:
        partners(*row)
