"""Print the small color certificate module. Lean checks each entry."""
from itertools import combinations, product


def options(n, minority):
    """Yield a quadruple, its full value, and the possible unit losses."""
    for start in range(n):
        for inner in combinations(range(1, n), 3):
            q = tuple((start + t) % n for t in (0, *inner))
            a, x, y, b = (i in minority for i in q)
            if a == b or x == y:
                continue
            exposed = {i for i, k in zip(q, q[1:] + q[:1])
                       if (i + 1) % n == k and (i in minority) != (k in minority)}
            yield q, 3 + int(a != x), exposed


def quad(q):
    return '⟨' + ','.join(map(str, q)) + '⟩'


def entry(n, colors):
    menu = list(options(n, colors))
    for q, price, exposed in menu:
        if price - len(exposed) >= 3:
            return f'.one {quad(q)}'
    if n <= 7:
        for (q, v, a), (r, w, b) in product(menu, repeat=2):
            if a.isdisjoint(b) and v + w >= n + 1:
                return f'.pair {quad(q)} {quad(r)}'
    raise ValueError((n, colors))


def book(n):
    print(f'def book{n} (a b d : Fin {n}) : Cover {n} :=')
    print('  match a.val,b.val,d.val with')
    for colors in combinations(range(n), 3):
        print('  | ' + ','.join(map(str, colors)) + ' => ' + entry(n, colors))
    print('  | _,_,_ => .one ⟨0,0,0,0⟩')
    print()
    print(f'theorem checked{n} : ∀ a b d : Fin {n}, a < b → b < d →')
    print(f'    Cover.test (three a b d) (book{n} a b d) := by decide +kernel')
    print()


if __name__ == '__main__':
    print("""module

public import SquareFold.Pair

/-! The 111 ordered minority triples. To regenerate this module from
the Lean directory run python3 three.py > SquareFold/Triples.lean.
The generator supplies data only. Kernel reduction verifies every row. -/
@[expose] public section
namespace SquareFold.Circle
""")
    for count in (6, 7, 8):
        book(count)
    print('end SquareFold.Circle')
