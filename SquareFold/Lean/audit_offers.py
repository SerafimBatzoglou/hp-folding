"""Compare every assignment and charge to the archived shift generator.

The new list puts an insertion at the plain column it consumes. Thus
an insertion from the last column, if present, precedes the first
ordinary match. No other cyclic permutation is allowed by the test.
"""
from ast import literal_eval
from subprocess import PIPE, Popen
from audit_readings import sample, row, alignment
from restore_centers import split
from switch_ends import ends

SOURCE = """
import SquareFold.DirectedWinner
open SquareFold.Alignment SquareFold.Units SquareHP
def word (d n : ℕ) := (List.range d).map (fun i => if n.testBit i then Letter.H else Letter.P)
def fields (m : Match ℤ ℤ) : List ℤ :=
  [if m.centerLeft then 1 else 0, if m.centerLeft then m.center else -m.center,
   if m.centerLeft then -m.tip else m.tip, if m.singleton then 1 else 2,
   m.charge, if m.insertion then 1 else 0, edgesUsed m]
def pieceData (n : ℤ) (L : List Offer) : List (List ℤ) :=
  let kept := trim n L
  let cost := bill n kept
  [kept.length,cost,cost/2] :: (L.map fields ++
    L.zipWith (fun x y => [entryX n x y,entryY n x y]) L.tail)
def offersFor (d n : ℕ) (even : Bool) : List (List (List (List ℤ))) :=
  let w := word d n
  let s := side w even
  let t := side w (!even)
  if e : Disjoint s t then
    if h : units t < units s then
      let A := reading e h false
      let B := reading e h true
      let best := proposal e h
      let price := bill (SquareFold.Sites.period w) best
      [[[price]]] :: (List.range A.a).flatMap fun k =>
        [true,false].map fun u =>
          let ms := A.offers B u k
          let cuts := divide ms
          let N := SquareFold.Sites.period w
          [ms.map fields,pieceData N cuts.1,pieceData N cuts.2]
    else []
  else []
#eval show IO Unit from do
  let tests : List (ℕ × ℕ × Bool) := TESTS
  for (d,n,k) in tests do
    IO.println (offersFor d n k)
"""


def piece_data(part, labels, n, stats):
    if not part:
        return [[0,0,0]]
    paid, w, plan = ends(part, n)
    caps = w//2-paid
    stats[10] += len(part)-len(plan)
    stats[11] += caps
    meta = [len(plan),w-2*caps,paid]
    result = [meta]+[labels[id(match)] for match in part]
    for (p,q,_),match in zip(part,part[1:]):
        a, b, charge = match
        u, v = (a[0]-p[-1])%n, (q[-1]-b[0])%n
        d, e, count = (u,v,len(b)) if labels[id(match)][0] else (v,u,len(a))
        assert d%2 == e%2
        if d%2:
            assert d >= 1 and e >= 3
            price = 4 if count == 2 else 2 if d == 1 else 1 if e == 3 else 3
        else:
            assert d >= 4 and e >= (4 if count == 1 else 2)
            price = 2+count
        assert charge <= price
        result.append([d,e])
        stats[12] += 1
    return result


def reference(centers, partners, stats, n):
    a, b = row(centers, partners, 1), row(centers, partners, -1)
    used = [0, 0]
    for k in range(len(a)):
        aligned = a, b[k:]+b[:k]
        for tie in (0, 1):
            old = alignment(a, b, k, tie)
            source = iter(old)
            original = []
            result = []

            def take(extra):
                left, right, cost = next(source)
                first = left[0] in centers
                x, y = (left, right) if first else (right, left)
                assert len(x) == 1 and x[0] in centers
                assert all(t in partners for t in y)
                backbone = sum(abs(x[0]-j) == 1 for j in y)
                assert not (extra and backbone)
                used[tie] += backbone
                stats[5] += backbone
                m = [int(first), x[0], y[-1], len(y), cost, int(extra), backbone]
                stats[1] += 1
                stats[2] += extra
                stats[3] += not extra and cost == 2
                original.append(m)
                return m

            for i, (p, q) in enumerate(zip(*aligned, strict=True)):
                if p[2] == q[2] == 0:
                    continue
                result.append(take(False))
                s = tie if p[2] == q[2] else int(p[2] > q[2])
                j = (i+1) % len(a)
                if aligned[s][i][3] and not aligned[1-s][j][2]:
                    item = take(True)
                    if j == 0:
                        result.insert(0, item)
                        stats[4] += 1
                    else:
                        result.append(item)
            assert next(source, None) is None
            stats[0] += 1
            # The archived routine starts at another seam. Its pieces
            # may be exchanged, but their *linear* order must agree.
            pieces = split(old, n)
            stats[7+len(pieces)] += 1
            labels = {id(match): m for match, m in zip(old, original, strict=True)}
            arcs = [piece_data(part, labels, n, stats) for part in pieces + [[]]*(2-len(pieces))]
            yield [result, sorted(arcs)]
    p = sum(abs(i-j) == 1 for i in centers for j in partners)
    assert max(used) <= 2*p
    stats[6] += 4*p


if __name__ == '__main__':
    assert __debug__
    tests = list(sample())
    stats = [0]*13
    for off in range(0, len(tests), 192):
        batch = tests[off:off+192]
        arg = ','.join(f'({d},{n},{"true" if p == 0 else "false"})'
                       for (d, n, p), _, _ in batch)
        with Popen(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
                   text=True, stdin=PIPE, stdout=PIPE) as lean:
            lean.stdin.write(SOURCE.replace('TESTS', '['+arg+']'))
            lean.stdin.close()
            for info, centers, partners in batch:
                raw = lean.stdout.readline()
                assert raw.startswith('['), raw
                [[[price]]], *rows = literal_eval(raw)
                actual = [[ms, sorted([a,b])] for ms,a,b in rows]
                d = info[0]
                ref = list(reference(centers, partners, stats, d+4+d%2))
                assert actual == ref, (info, centers, partners, actual, ref)
                # True gives the first row tie priority (tie = 0).
                candidates = [arc[0][1] for _, arcs in ref[::2] for arc in arcs]
                assert price == max([0]+candidates), (info, price, candidates)
            assert not lean.stdout.read() and lean.wait() == 0
    print(f'{stats[0]} alignments, {stats[1]} offers, {stats[2]} insertions, '
          f'{stats[3]} singleton deductions, {stats[4]} cyclic insertions, '
          f'{stats[5]} backbone incidences within {stats[6]} allowed. '
          f'{stats[7:10]} lists with 0, 1 or 2 parts. '
          f'{stats[10]} dropped doubles, {stats[11]} unit caps, '
          f'{stats[12]} transitions, {len(tests)} winning bills. All comparisons passed.')
