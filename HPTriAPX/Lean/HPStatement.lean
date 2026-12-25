module
public import NPComplete.CookLevin.TM0
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Order.Hom.Basic

/-! Specification for independent comparison. No HP library, reduction or
complexity class is imported. Only the single-tape machine model is shared. -/
@[expose] public section
namespace HPClaim
open NPComplete.CookLevin

abbrev Bits := List (Fin 2)
abbrev Tape := List Bool
abbrev Ratio := {r : ℚ // 1 < r}
abbrev Point := ℤ × ℤ
abbrev Placement (w : Bits) := Fin w.length → Point

/-- Hexagonal distance one in the basis with angle 120 degrees. -/
def edge (p q : Point) : Prop :=
  let dx := q.1 - p.1
  let dy := q.2 - p.2
  max (max dx.natAbs dy.natAbs) (dx-dy).natAbs = 1

def legal {w : Bits} (p : Placement w) : Prop :=
  Function.Injective p ∧ ∀ i j, i.val + 1 = j.val → edge (p i) (p j)

instance (p q : Point) : Decidable (edge p q) := by unfold edge; infer_instance

/-- The bit 1 is H. Count each pair once in increasing order. -/
def contacts (w : Bits) (p : Placement w) : ℕ :=
  (Finset.univ.filter fun ij : Fin w.length × Fin w.length =>
    ij.1.val + 1 < ij.2.val ∧ w.get ij.1 = 1 ∧ w.get ij.2 = 1 ∧
    edge (p ij.1) (p ij.2)).card

/-- Axis codes 00, 01, 10 for horizontal, vertical, diagonal.
The third bit indicates a negative step. No initial point is sent. -/
def directions (w : Bits) (p : Placement w) : Bits :=
  (List.ofFn fun i : Fin (w.length-1) =>
    let a := p ⟨i.val, by omega⟩
    let b := p ⟨i.val+1, by omega⟩
    let x := b.1 - a.1
    let y := b.2 - a.2
    ([if x ≠ 0 ∧ y ≠ 0 then 1 else 0,
      if x = 0 then 1 else 0,
      if x < 0 ∨ y < 0 then 1 else 0] : Bits)).flatten

def separated (w : Bits) : Prop :=
  ∀ i, w.get i = 1 → 0 < i.val ∧ i.val + 1 < w.length ∧
    ∀ j : Fin w.length, i.val + 1 = j.val → w.get j ≠ 1

def hydrophobics (w : Bits) :=
  (Finset.univ.filter fun i => w.get i = 1).card

def blocks (w : Bits) :=
  (Finset.univ.filter fun i => w.get i = 1 ∧
    ∀ j : Fin w.length, j.val + 2 = i.val → w.get j ≠ 1).card

def tape (w : Bits) : Tape := w.map fun b => b == 1
def pair (x y : Tape) : Tape := (x.flatMap fun b => [true, b]) ++ [false] ++ y
def precision (r : Ratio) : Tape :=
  pair (Computability.encodeNat r.val.num.toNat) (Computability.encodeNat r.val.den)

def polynomial {X Y : Type} (a : X → Tape) (b : Y → Tape) (f : X → Y) : Prop :=
  Nonempty (TM0ComputableInPolyTime a b f)

structure Problem where
  domain : Bits → Prop
  feasible : Bits → Bits → Bool
  objective : Bits → Bits → ℕ
  maximize : Bool

namespace Problem
variable (P : Problem)
abbrev Input := {x : Bits // P.domain x}
abbrev Query := P.Input × Bits
def input (x : P.Input) := tape x.val
def query (q : P.Query) := pair (P.input q.1) (tape q.2)

/-- A polynomial verifier, natural-valued objective on feasible pairs,
and a constant-factor algorithm on every valid instance. -/
def inAPX : Prop :=
  (∃ bound : Polynomial ℕ, ∀ x : P.Input, ∀ y, P.feasible x.val y = true →
    y.length ≤ bound.eval x.val.length) ∧
  polynomial P.query Computability.encodeBool (fun q => P.feasible q.1.val q.2) ∧
  polynomial (fun q : {q : P.Query // P.feasible q.1.val q.2 = true} => P.query q.val)
    Computability.encodeNat (fun q => P.objective q.val.1.val q.val.2) ∧
  ∃ (c : ℕ) (a : P.Input → Bits), 0 < c ∧ polynomial P.input tape a ∧
    ∀ x, P.feasible x.val (a x) = true ∧ ∀ y, P.feasible x.val y = true →
      if P.maximize then P.objective x.val y ≤ c * P.objective x.val (a x)
      else P.objective x.val (a x) ≤ c * P.objective x.val y

/-- Each requested factor gives one output word and a converter. The
target factor is independent of the input. Time bounds are for each
fixed request, with uniform computability in the request as well. -/
def reduces : Prop :=
  ∃ (g : Ratio ≃o Ratio) (word : Ratio → P.Input → Bits)
    (convert : Ratio → P.Input → Bits → Bits),
    Nonempty (TM0Computable precision precision g) ∧
    Nonempty (TM0Computable precision precision g.symm) ∧
    Nonempty (TM0Computable (fun z : Ratio × P.Input => pair (precision z.1) (P.input z.2))
      tape (fun z => word z.1 z.2)) ∧
    Nonempty (TM0Computable (fun z : Ratio × P.Query => pair (precision z.1) (P.query z.2))
      tape (fun z => convert z.1 z.2.1 z.2.2)) ∧
    ∀ r, polynomial P.input tape (word r) ∧
      polynomial P.query tape (fun q => convert r q.1 q.2) ∧
      ∀ x, let w := word r x
           separated w ∧ (∀ y, P.feasible x.val (convert r x y) = true) ∧
           ∀ p : Placement w, legal (w := w) p →
             (∀ q : Placement w, legal (w := w) q →
               (contacts w q : ℚ) ≤ (g r).val * contacts w p) →
             let z := convert r x (directions w p)
             ∀ y, P.feasible x.val y = true →
               if P.maximize then (P.objective x.val y : ℚ) ≤ r.val * P.objective x.val z
               else (P.objective x.val z : ℚ) ≤ r.val * P.objective x.val y

end Problem

def hardness : Prop := ∀ P : Problem, P.inAPX → P.reduces

/-- NP via a deterministic polynomial verifier with bounded witnesses. -/
def inNP {X : Type} (enc : X → Tape) (L : X → Prop) : Prop :=
  ∃ (b : Polynomial ℕ) (v : X → Tape → Bool),
    (∀ x, L x ↔ ∃ y, y.length ≤ b.eval (enc x).length ∧ v x y = true) ∧
    polynomial (fun z : X × Tape => pair (enc z.1) z.2) Computability.encodeBool
      (fun z => v z.1 z.2)

/-- A single constant works for every language. The equation fixes
the positive threshold uniquely from the output word. -/
def fixedGap : Prop :=
  ∃ k : ℕ, 1 < k ∧ ∀ {X : Type} (enc : X → Tape) (L : X → Prop), inNP enc L →
    ∃ f : X → Bits, polynomial enc tape f ∧ ∀ x,
      let w := f x
      separated w ∧ ∃ u : ℕ, 0 < u ∧ 2*u + blocks w = 4*hydrophobics w ∧
      (∀ p : Placement w, legal (w := w) p → contacts w p ≤ u) ∧
      (L x → ∃ p : Placement w, legal (w := w) p ∧ contacts w p = u) ∧
      (¬L x → ∀ p : Placement w, legal (w := w) p → k * contacts w p ≤ (k-1) * u)

end HPClaim
