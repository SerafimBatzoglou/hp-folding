"""Compare Lean's complete splices with the original Python track and turns."""
from itertools import product

from check_cut_grid import arms, diagonal, neighbor, run


def expected(n, gap, a, b, c, d, r, s):
    draw = arms.drawer([r, s])

    def line(o, layer):
        step = gap + 4*o + 2*layer
        _, points = draw([o+i*step for i in range(n)], "slabs", {}, layer, layer ^ o)
        return points

    path = line(0, 0)
    path.extend(diagonal.top_ac(n-1, a))
    path.extend(line(0, 1))
    path.extend(diagonal.bottom_cb(b))
    path.extend(line(1, 0))
    path.extend(diagonal.top_bd(n-1, c))
    path.extend(line(1, 1))
    path.extend((-i, 0, 1) for i in range(1, d//2+1))
    path.extend((-i, 0, 0) for i in range(d//2, 0, -1))
    path.append(path[0])
    return path


def main():
    remaining = set(product([1, 2, 4, 5, 8, 17], [2, 4, 14], [8, 10, 36],
                            [1, 3, 21], [8, 20], [1, 15], [0, 1], [0, 1]))
    count, edges = len(remaining), 0
    for line in run("CheckCutTurns"):
        data = list(map(int, line.split()))
        args, length = tuple(data[:8]), data[8]
        remaining.remove(args)
        flat = iter(data[9:])
        points = list(zip(flat, flat, flat, strict=True))
        assert len(points) == length+1 and len(set(points)) == length, args
        assert points[-1] == points[0], args
        assert all(neighbor(x, y) for x, y in zip(points, points[1:])), args
        assert points == expected(*args), args
        edges += length
    assert not remaining
    print(count, "circuits matched,", edges, "edges")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
