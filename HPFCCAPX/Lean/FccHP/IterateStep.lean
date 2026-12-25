module

public import FccHP.IterateIndexed

/-! The successor has the same input type and retains every designated reading. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

namespace System
variable (B : System N)

def step (t : ℕ) : System N :=
  indexed (Number.nodes B.tests N t) (Number.arcs B.tests N t)
    (compressed B.src binary t) (address Table.Symbol B.tests N t)

def raise (t : ℕ) (u : B.Labeling) : (B.step t).Labeling :=
  put (Number.nodes B.tests N t) (Compare.lift B.src binary t u)

def lower (t : ℕ) (u : (B.step t).Labeling) : B.Labeling :=
  recover B.src binary listSymbols (get (Number.nodes B.tests N t) u)

theorem raise_bits (t : ℕ) (u : B.Labeling) : (B.step t).read (B.raise t u) = B.read u := by
  let a := Compare.lift B.src binary t u
  let v := Number.nodes B.tests N t
  have e : get v (put v a) = a := by funext x; simp [get,put]
  change readout (get v (put v a)) = bits B.src u
  rw [e]
  exact read_lift B.src binary t u

theorem raise_ok (pos : 0 < t) (u : B.Labeling) (ok : B.accepts u) :
    (B.step t).accepts (B.raise t u) :=
  indexed_yes (Number.nodes B.tests N t) (Number.arcs B.tests N t) (compressed B.src binary t)
    (address Table.Symbol B.tests N t) _ (lift_ok B.src binary pos u ok)

theorem lower_bound (h : 0 < N) (le : N ≤ B.tests) (large : target 16 ≤ t)
    (u : (B.step t).Labeling) {a : ℚ} (ha : 0 ≤ a) (c : Word N)
    (old : a * diff c (B.read (B.lower t u)) ≤ B.error (B.lower t u)) :
    Compare.next t a * diff c ((B.step t).read u) ≤ (B.step t).error u := by
  have big : target (Fintype.card Table.Symbol) ≤ t := by rw [Table.alphabet]; exact large
  have e := indexed_error (Number.nodes B.tests N t) (Number.arcs B.tests N t)
    (compressed B.src binary t) (address Table.Symbol B.tests N t) u
  exact (Compare.round B.src binary listSymbols (get (Number.nodes B.tests N t) u)
    h le big ha c old).trans_eq e.symm

end System

end FccHP.Iterate
