"""Check the recursive quadratic programs by coordinate monomials and generator suffix swaps."""
import sys
from check_tower_path import inverse, mul
from check_woven import table


def bits(w, a):
    return format(a, f"0{w}b")[::-1]


def check(lines):
    data = iter(lines)
    products = loops = layers = nodes = 0

    def expect(*fields):
        if next(data).split() != list(map(str, fields)):
            raise ValueError(("wrong record", fields[:4]))

    for d in range(7):
        w = 1 << d
        n = 1 << w
        first = range(n) if d <= 3 else [0, 1, n//2, n-1, n//3, n//7, 12345]
        second = range(n) if d <= 3 else [1, n-1, n//5, 54321]
        for a in first:
            p = q = a
            for i in range(8):
                if i in (0, 1, 3, 7):
                    expect("R", d, a, i, bits(w, p), bits(w, q))
                    loops += 2
                p, q = mul(w, p, p), inverse(w, q)
            for b in second:
                expect("P", d, a, b, bits(w, mul(w, a, b)))
                products += 1
    for d in range(7):
        n = 1 << (1 << d)
        for a, b in [(n//3+1, n//7+1), (n-1, n//2)]:
            row = [(a, b)]
            for i in range(d+1):
                w = 1 << (d-i)
                cells = [bits(w, mul(w, x, y)) for x, y in row]
                expect("T", d, a, b, i, table(cells))
                layers += 1
                nodes += len(row)
                # Split consecutive halves. Enumerate the four children in product order.
                if i < d:
                    half = 1 << (w//2)
                    row = [(p, q) for x, y in row for p in (x % half, x//half)
                           for q in (y % half, y//half)]
    if next(data, None) is not None:
        raise ValueError("trailing rows")
    return products, loops, layers, nodes


def main(lines):
    a, b, c, d = check(lines)
    print(f"{a} products, {b} loop outputs, {c} full layers with {d} indexed answers")
    for prefix, col in [("R 0", 4), ("R 0", 5), ("P 0", 3), ("P 0", 4), ("T 0", 5)]:
        altered = lines.copy()
        i = next(i for i, s in enumerate(altered) if s.startswith(prefix))
        fields = altered[i].split()
        val = fields[col]
        fields[col] = ("1" if val[0] == "0" else "0")+val[1:]
        altered[i] = " ".join(fields)
        try:
            check(altered)
        except ValueError:
            continue
        raise ValueError("undetected corruption")
    print("5 deliberate corruptions detected")


if __name__ == "__main__":
    main(list(sys.stdin))
