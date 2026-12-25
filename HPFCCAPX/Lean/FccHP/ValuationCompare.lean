module

public import FccHP.ValuationExtend

/-! Handle thresholds outside the represented range and require the separate feasibility output. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

def finish (m : ℕ) (d : Mode) (z : ℕ) (carry ok : Bool) :=
  ok && if z < 2^m then carry else
    match d with
    | .maximize => false
    | .minimize => true

theorem finish_ok (m : ℕ) (d : Mode) (v : ℕ → Bool) (z : ℕ) (ok : Bool) :
    finish m d z (decide (d.dominates (low v m) (z % 2^m))) ok =
      (ok && decide (d.dominates (low v m) z)) := by
  unfold finish
  split
  · rw [Nat.mod_eq_of_lt (by assumption)]
  have p := range v m
  cases d <;> simp [Mode.dominates,show ¬z ≤ low v m by omega,show low v m ≤ z by omega]

namespace Bundle
variable (B : Bundle t n)

def comparator (d : Mode) (z m : ℕ) : Circuit t (n+1+m+1) :=
  let s := B.loop d z m
  (s.add s.ok (finish m d z)).C

theorem compare_ok (d : Mode) (z m : ℕ) (w : Bits t) :
    (B.comparator d z m).accept w = true ↔ B.status w = true ∧
    d.dominates (low (B.digits w) m) z := by
  let s := B.loop d z m
  obtain ⟨a,_,c⟩ := B.invariant d z w m
  have e : (B.comparator d z m).accept w = finish m d z (s.C.accept w) (s.status w) :=
    (s.extend s.ok (finish m d z) w).2.2
  rw [e,show s.status w = _ from a,show s.C.accept w = _ from c,finish_ok,
    Bool.and_eq_true,decide_eq_true_eq]

end Bundle
end FccHP.Valuation
