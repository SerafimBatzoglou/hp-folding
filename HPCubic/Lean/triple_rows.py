"""Generate width-three certificates. The checker proves all coordinate,
time and contact claims in Lean, including the variable-height edges.
"""
import argparse
from itertools import accumulate

from elastic_rows import HERE, compact, narrow
import crossings
import slabs
import spaced

# Identifiers of Python routines. Each row has a fixed skeleton. An entry
# "dc5" denotes the number (d-c-5)/2 of extra pairs of steps.
PARAMS = {"Twice": "cdn", "Short": "cdn", "Across": "aucdn",
          "Rich": "aucdn", "Trio": "aubvcdn", "Spaced": "abuvcdn"}
ASSUME = {
    "Twice": ("4", 3, "7 ≤ c ∧ c+3 ≤ d", "0 2 3 5 c"),
    "Short": ("2", 2, "7 ≤ c ∧ c+3 ≤ d", "1 4 c"),
    "Across": ("u", 2, "3 ≤ a ∧ a+3 ≤ u ∧ u+5 ≤ c ∧ c+3 ≤ d", "a u+2 c"),
    "Rich": ("u", 3, "3 ≤ a ∧ a+3 ≤ u ∧ u+5 ≤ c ∧ c+3 ≤ d", "0 a u+1 u+2 c"),
    "Trio": ("v", 3, "3 ≤ a ∧ a+3 ≤ u ∧ u+3 ≤ b ∧ b+3 ≤ v ∧ v+3 ≤ c ∧ c+3 ≤ d",
             "a u b c"),
    "Spaced": ("v", 3, "3 ≤ a ∧ a+2 ≤ b ∧ b+3 ≤ u ∧ u+4 ≤ v ∧ v+3 ≤ c ∧ c+3 ≤ d",
               "a b u c"),
}


def cases(name):
    if name in ("Twice", "Short"):
        for i in (0, 1):
            seq = (narrow.twice(0, 7, 10+2*i) if name == "Twice"
                   else slabs.two_short(0, 3, 3+2*i))
            pairs = [(0, 3), (2, 5), (2, 7)] if name == "Twice" else [(1, 4), (4, 7)]
            yield seq, {5: "c07", **({9: "dc5"} if i else {})}, pairs
    elif name in ("Across", "Rich"):
        pairs = [(3, 8), (8, 11)] + ([(0, 7)] if name == "Rich" else [])
        yield crossings.across(3, 6, 11, 14), {1: "a03", 4: "ua3", 9: "cu5", 11: "dc3"}, pairs
    elif name == "Trio":
        for base, edges, path in narrow.THREE:
            gaps = [3+2*((base >> i) & 1) for i in range(6)]
            t = list(accumulate(gaps, initial=0))
            heights = {i: code for i, code in zip(edges, ("a03", "ua3", "bu3", "vb5", "cv3", "dc5")) if i}
            yield (narrow.expand(0, edges, path, [0]*6), heights,
                   [(t[1], t[2]), (t[2], t[3]), (t[2], t[5])])
    else:
        for i in (0, 1):
            c = 15+2*i
            yield (spaced.spaced(3, 5, 8, 12, c, c+3),
                   {1: "a03", 4: "ba2", 6: "ub3-", 9: "vu4", c: "dc3g",
                    **({14: "cv5"} if i else {})}, [(3, 8), (5, 8), (8, c)])


def tree(name, items, timing=False):
    def choose(a, b, left, right):
        if timing:
            return f'((h{a}.eq (h{b}.add (Num.lit _ 3))).loc {left} {right})'
        return f'(if {a} = {b}+3 then {left} else {right})'
    if name == "Trio":
        return choose("d", "c", choose("v", "b", *items[:2]), choose("v", "b", *items[2:]))
    if name == "Spaced":
        return choose("c", "v", *items)
    if len(items) == 1:
        return items[0]
    return choose("d", "c", *items)


def data(name, sample):
    seq, heights, pairs = sample
    pts = [(x, y, -z) for x, y, z in seq]
    p = pts.index((1, 1, 0))
    q = len(pts)-1
    assert pts[q] == (2, 2, 0)
    heights[q] = "nd2"
    pts.extend([(2, 3, 0), (3, 3, 0)])
    hot = sorted({i for pair in pairs for i in pair})
    assert len(hot) == len(ASSUME[name][3].split())
    for a, b in pairs:
        assert a+1 < b and sum(abs(x-y) for x, y in zip(pts[a], pts[b])) == 1
    return pts, p, q, heights, pairs, hot


def amount(code, timing=False):
    a, b, n = code[:3]
    if timing:
        first = f'h{a}' if b == '0' else f'(h{a}.sub h{b})'
        return f'(Cost.Num.div ({first}.sub (Num.lit _ {n})) (Num.lit _ 2))'
    first = a if b == '0' else f'{a}-{b}'
    return f'({first}-{n})/2'


def row(name, i, sample):
    pts, p, q, heights, pairs, hot = data(name, sample)
    cells, cost = [], []
    for j, (x, y) in enumerate(zip(pts, pts[1:])):
        kind, value, term = "fixed", "0", "zero"
        if j in heights:
            code = heights[j]
            kind = {"-": "down", "g": "out"}.get(code[-1], "vert")
            value, term = amount(code), amount(code, True)
        cells.append(f"(⟨{compact(x)},{compact(y)},.{kind}⟩,{value})")
        cost.append(f"  refine timed_cons _ {term} ?_")
    body = ",\n   ".join(cells)
    steps = "\n".join(cost)
    tag = name+str(i)
    args = PARAMS[name]
    use = " ".join(args)
    zeros = " ".join("0" for _ in args)
    typed = " ".join(f"(h{v} : Num x {v})" for v in args)
    inp = " ".join(f"({v} r)" for v in args)
    path = f"path{tag}"
    code = f"""
def {path} ({use} : ℕ) : Trace :=
  [{body}]

def hot{tag} := {compact(hot)}
def edges{tag} : List Edge := {compact(pairs)}

theorem check{tag} ({use} : ℕ) :
    check 3 (shape ({path} {use})) hot{tag} edges{tag} := by
  change check 3 (shape ({path} {zeros})) hot{tag} edges{tag}
  decide +kernel

theorem ready{tag} ({use} : ℕ) : Ready ({path} {use}) := heights_ready rfl

theorem time{tag} {{{use} : U → ℕ}} {typed} :
    TimedTrace 3 x (fun r => {path} {inp}) := by
  have zero := Num.lit x 0
  unfold {path}
{steps}
  exact timed_nil _ _
"""
    pin_calc = 'rfl' if name in ('Short', 'Twice') else f'by simp only [{path},tick]; omega'
    proof = f"""apply req.draw (p := {p}) (q := {q}) free (check{tag} {use}) (ready{tag} {use})
      (by decide) (by simp only [{path},Elastic.width]; omega)
      ({pin_calc}) rfl (by simp only [{path},tick]; omega) rfl
      (by simp only [{path},tick]; omega) rfl (by decide)
    intro j hj
    simp only [hot{tag},List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with {"|".join(["rfl"]*len(hot))} <;> simp only [{path},tick]
"""
    for j in range(len(hot)):
        proof += f"    · exact shift_H h{j} (by omega)\n"
    timing = f'(time{tag} {" ".join("h"+a for a in args)} _ hi)'
    if name in ("Trio", "Spaced"):
        # Arithmetic on arbitrary heights, before substituting the quotients.
        hs = {idx: f'e{j}' for j, idx in enumerate(heights)}
        statements = []
        for j, arg in enumerate(heights.values()):
            x, y, z = arg[:3]
            statements.append(f'{x} = {y}+{z}+2*e{j}')
        if name == "Trio":
            if i in (0, 2):
                statements.append("v = b+3")
            if i in (0, 1):
                statements.append("d = c+3")
        elif i == 0:
            statements.append("c = v+3")
        def at(j):
            return ''.join(f'2*{hs.get(r, 0)}+1+(' for r in range(j)) + '0' + ')'*j
        times = [q+2, p, q, q+1, *hot]
        values = ['n', 'v', 'd', 'n-1', *ASSUME[name][3].split()]
        conclusions = ' ∧\n    '.join(f"{at(j)} = {y}" for j,y in zip(times, values))
        facts = '\n    '.join(f'(f{j} : {v})' for j,v in enumerate(statements))
        code += f"""
theorem clock{tag} ({use} {" ".join(hs.values())} : ℕ)
    {facts} :
    {conclusions} := by omega
"""
        substitutions = " ".join(f'({amount(arg)})' for arg in heights.values())
        obtain = (f"obtain ⟨len,one,two,last,t0,t1,t2,t3⟩ := clock{tag} {use}\n"
                  f"      {substitutions}\n      " + " ".join(["(by omega)"]*len(statements)))
        proof = (obtain + f"""
    apply req.draw (p := {p}) (q := {q}) free (check{tag} {use}) (ready{tag} {use})
      (by decide) len one rfl two rfl last rfl (by decide)
    intro j hj
    simp only [hot{tag},List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
""" + "".join(f"    · exact shift_H h{r} t{r}\n" for r in range(4)))
    return code, f'paint 3 ({path} {use})', proof, timing


def module(name, prev):
    rows = [row(name, i, s) for i, s in enumerate(cases(name))]
    path = tree(name, [z[1] for z in rows])
    timed = tree(name, [z[3] for z in rows], True)
    args = PARAMS[name]
    use = " ".join(args)
    typed = " ".join(f"(h{v} : Num x {v})" for v in args)
    inp = " ".join(f"({v} r)" for v in args)
    pos, k, spacing, times = ASSUME[name]
    marks = "\n".join(f"    (h{i} : s.H ({v}))" for i,v in enumerate(times.split()))
    parity = " ∧ ".join(f"{v}%2 = {int(v in 'abc')}" for v in args)
    if len(rows) == 1:
        proofs = "  " + rows[0][2].replace("\n    ", "\n  ")
        simp = f"  unfold line{name}"
    else:
        proofs = "  split_ifs\n" + "".join("  · " + z[2] for z in rows)
        simp = f"  simp only [line{name},ite_apply]"
    body = "".join(z[0] for z in rows)
    return f"""module

public import CubicHP.{prev}

/-! Generated by triple_rows.py. The unbounded times are parameters. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Ribbon
open Weave Elastic Cost CubicHP.Machine.Stack
variable {{U : Type}} {{x : U → Bits}}
{body}
def line{name} ({use} : ℕ) : Line := {path}

set_option maxHeartbeats 1800000 in
theorem paid{name} {{s : Board}} {{{use} : ℕ}} (req : Request s {pos} d n {k}) (free : Bool)
    (gaps : {spacing} ∧ d+2 ≤ n)
    (parity : {parity})
{marks} :
    s.Draw free (line{name} {use}) := by
  unfold line{name}
{proofs}
theorem time{name} {{{use} i : U → ℕ}} {typed} (hi : Num x i) :
    Location x (fun r => line{name} {inp} (i r)) := by
{simp}
  exact {timed}

end CubicHP.Ratio.Slide.Ribbon
"""


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    write = parser.parse_args().write
    prev = 'TrackTripleExit'
    for name in PARAMS:
        content = module(name, prev)
        prev = 'TrackTriple'+name
        dest = HERE / 'CubicHP' / (prev+'.lean')
        if write:
            dest.write_text(content)
        elif dest.read_text() != content:
            raise SystemExit(f'{dest} differs from the regenerated table')
    print('12 three-gap paths matched')
