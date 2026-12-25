module

public import Mathlib.Data.Int.Basic

/-! Local scheduling rules in the replay coordinates. Signed lengths
mark an H immediately before the destination. The values are in
half contacts. A valid schedule will still need a physical realization
of these rules. -/
@[expose] public section
namespace SquareFold.Replay

abbrev Gaps := List ℤ
abbrev Options := List (ℕ × ℤ)

structure Record where
  a : Gaps
  b : Gaps
  face : ℕ
  value : ℤ
deriving Repr, DecidableEq

def flip : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | 6 => 7
  | 7 => 6
  | k => k

def span (a : Gaps) := (a.map Int.natAbs).sum

def even (f d e r : ℕ) : Options :=
  if f = 7 then []
  else if f = 6 then
    if d = 2 then (if e = 2 ∧ r = 0 then [(6,4)] else [])
    else if r ≠ 0 then (if e = 2 ∨ r = 2 ∨ d ≥ 6 then [(6,4)] else [])
    else [(if e = 2 ∨ d ≥ 6 then 3 else 1,2)]
  else if r ≠ 0 then
    (if d ≥ 4 ∧ (f = 2 ∨ f = 3 ∨ e = 2 ∨ d ≥ 6) then
      [(if r = 2 then 2 else 0,4)] else []) ++
    (if (d ≥ 4 ∧ e ≥ 4) ∨ (d = 2 ∧ (min e r = 2 ∨ f = 2 ∨ f = 3)) then [(6,4)] else [])
  else
    [(if min d e ≥ 4 then 3 else f ||| (if d = 2 then 1 else 0) |||
      (if e = 2 then 2 else 0),2)] ++
    (if f = 3 ∨ (f = 2 ∧ d = 2) then [(if e = 2 then 2 else 0,4)] else [])

def odd (f d e r : ℕ) : Options :=
  if f < 4 then
    if r = 0 then [(3,2)] ++ (if f = 3 then [(0,6)] else [])
    else [(6,4)] ++ (if d ≥ 5 then [(if r = 2 then 2 else 0,4)] else []) ++
      (if 2 ≤ f then [(if r = 2 then 3 else 1,4)] else [])
  else if f = 7 then
    (if r ≠ 0 then [(if r = 2 then 2 else 0,4)] else []) ++
    (if e ≥ 5 then (if r = 0 then [(3,2)] else [(6,4)]) else [])
  else []

structure Ends where
  short : Bool
  front : ℤ
  back : ℤ
  mid : ℤ

def ends (a : Gaps) : Ends :=
  if span a = 2 then ⟨true,0,0,if a.headD 0 < 0 then 1 else 0⟩
  else ⟨false,if a.headD 0 = -2 then 1 else 0,if a.getLastD 0 < 0 then 1 else 0,0⟩

def loops (e : Ends) (free : Bool) : List (ℕ × ℤ × ℤ) :=
  if e.short then [(1,0,e.mid)] else [(0,e.front,e.front)] ++
    (if free then [(1,e.back,e.back)] else [])

def horizontal (x y : Gaps) (f : ℕ) : Options :=
  let a := ends x
  let b := ends y
  let l := f % 2 == 1
  let r := f ≥ 2
  (if !a.short && !b.short then [(3,2*(1+a.front*b.front+a.back*b.back))] else []) ++
  (if r ∧ (a.short ∨ l) then [(if b.short then 2 else 0,2*(2+a.back+b.front))] else []) ++
  (if l ∧ (b.short ∨ r) then [(if a.short then 1 else 0,2*(2+b.back+a.front))] else []) ++
  (loops a l).flatMap fun p => (loops b (decide r)).map fun q =>
    (p.1+2*q.1,2*(1+p.2.1+q.2.1+p.2.2*q.2.2))

/-- Split the partner arm after t advances. A zero split selects
the signed horizontal rule instead. -/
def options (x y : Gaps) (f t : ℕ) : Options :=
  if t = 0 then
    if f < 4 ∧ span x % 2 = 0 ∧ span y % 2 = 0 then horizontal x y f else []
  else if t ≤ y.length then
    let d := span x
    let e := span (y.take t)
    let r := span (y.drop t)
    if d%2 ≠ e%2 ∨ r%2 ≠ 0 then []
    else if d%2 = 0 then even f d e r else odd f d e r
  else []

/-- A witness selects two nonempty prefixes, the arm containing
the partner(s), the split and an option from the move table. -/
def move (z : Record) (w : ℕ) : Option Record := do
  let i := w%4+1
  let j := w/4%4+1
  let t := w/16%8
  let side := w/128%2 == 1
  if i > z.a.length ∨ j > z.b.length then none else
  let x := z.a.take i
  let y := z.b.take j
  let choices := if side then options y x (flip z.face) t else options x y z.face t
  let (f,gain) ← choices[w/256]?
  return ⟨z.a.drop i,z.b.drop j,if side then flip f else f,z.value+gain⟩

def covers (z r : Record) : Bool :=
  z.a == r.a && z.b == r.b && decide (r.value ≤ z.value) &&
    (z.face == r.face || (decide (z.face < 4) && (z.face &&& r.face) == r.face))

end SquareFold.Replay
