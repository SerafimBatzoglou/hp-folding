import NPComplete.CookLevin.Classes
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs

/-!
The challenge for the unrestricted square-lattice HP theorem. Only the
standard single-tape machine library and Mathlib are used here.
-/
namespace SquareChallenge
open NPComplete.CookLevin

abbrev Bits := List (Fin 2)
abbrev Point := ℤ × ℤ
abbrev Request := {r : ℚ // 1 < r}

def tape (s : Bits) := s.map finTwoEquiv
def precision (r : Request) :=
  pairBits (Computability.encodeNat r.val.num.toNat) (Computability.encodeNat r.val.den)

def distance (p q : Point) := (p.1-q.1).natAbs + (p.2-q.2).natAbs

def legal (s : Bits) (p : Fin s.length → Point) :=
  Function.Injective p ∧ ∀ i j, i.val + 1 = j.val → distance (p i) (p j) = 1

/-- 1 means H. The strict index inequality counts each pair once and
    excludes consecutive backbone neighbors. -/
def contacts (s : Bits) (p : Fin s.length → Point) : ℕ :=
  let h := (Finset.univ : Finset (Fin s.length)).filter fun i => s.get i = 1
  ((h ×ˢ h).filter fun ij =>
    ij.1.val + 1 < ij.2.val ∧ distance (p ij.1) (p ij.2) = 1).card

/-- The four moves are east 000, west 001, north 010, south 011.
    Translation of a walk has no effect on its representation. -/
def direction (a b : Point) : Bits :=
  if a.1 ≠ b.1 then [0,0,if a.1 < b.1 then 0 else 1]
  else [0,1,if a.2 < b.2 then 0 else 1]

def steps (s : Bits) (p : Fin s.length → Point) : Bits :=
  (List.ofFn fun i : Fin (s.length - 1) =>
    direction (p ⟨i.val,by omega⟩) (p ⟨i.val+1,by omega⟩)).flatten

def approximates (s : Bits) (p : Fin s.length → Point) (r : Request) :=
  ∀ q, legal s q → (contacts s q : ℚ) ≤ r.val * contacts s p

/-- A binary optimization problem may have a promised input domain.
    Both feasibility testing and binary objective evaluation are timed
    against the actual encoded data. -/
structure Problem where
  domain : Bits → Prop
  feasible : Bits → Bits → Bool
  value : Bits → Bits → ℕ
  maximize : Bool

namespace Problem
variable (U : Problem)
abbrev Input := {x : Bits // U.domain x}
abbrev Query := U.Input × Bits
abbrev Valid := {q : U.Query // U.feasible q.1.val q.2 = true}

def input (x : U.Input) := tape x.val
def query (q : U.Query) := pairBits (U.input q.1) (tape q.2)

def APX : Prop :=
  (∃ P : Polynomial ℕ, ∀ (x : U.Input) y, U.feasible x.val y = true →
    y.length ≤ P.eval x.val.length) ∧
  Nonempty (TM0ComputableInPolyTime U.query Computability.encodeBool
    (fun q => U.feasible q.1.val q.2)) ∧
  Nonempty (TM0ComputableInPolyTime (fun q : U.Valid => U.query q.val)
    Computability.encodeNat (fun q => U.value q.val.1.val q.val.2)) ∧
  ∃ B : ℕ, 0 < B ∧ ∃ seed : U.Input → Bits,
    Nonempty (TM0ComputableInPolyTime U.input tape seed) ∧
    ∀ x, U.feasible x.val (seed x) = true ∧
    ∀ z, U.feasible x.val z = true →
      if U.maximize then U.value x.val z ≤ B * U.value x.val (seed x)
      else U.value x.val (seed x) ≤ B * U.value x.val z

/-- The target request depends only on the requested factor and source
    problem. The converter sees the source instance and the walk's steps.
    Quality compares with every feasible solution, including zero values. -/
def reduces : Prop :=
  ∃ (ratio : Request → Request) (emit : Request → U.Input → Bits)
    (recover : Request → U.Input → Bits → Bits),
    Nonempty (TM0Computable precision precision ratio) ∧
    Nonempty (TM0Computable
      (fun z : Request × U.Input => pairBits (precision z.1) (U.input z.2))
      tape (fun z => emit z.1 z.2)) ∧
    Nonempty (TM0Computable
      (fun z : Request × U.Query => pairBits (precision z.1) (U.query z.2))
      tape (fun z => recover z.1 z.2.1 z.2.2)) ∧
    ∀ r : Request,
      Nonempty (TM0ComputableInPolyTime U.input tape (emit r)) ∧
      Nonempty (TM0ComputableInPolyTime U.query tape (fun q => recover r q.1 q.2)) ∧
      ∀ x : U.Input, (∀ y, U.feasible x.val (recover r x y) = true) ∧
      ∀ p, legal (emit r x) p → approximates (emit r x) p (ratio r) →
        let y := recover r x (steps (emit r x) p)
        ∀ z, U.feasible x.val z = true →
          if U.maximize then (U.value x.val z : ℚ) ≤ r.val * U.value x.val y
          else (U.value x.val y : ℚ) ≤ r.val * U.value x.val z

end Problem
end SquareChallenge
