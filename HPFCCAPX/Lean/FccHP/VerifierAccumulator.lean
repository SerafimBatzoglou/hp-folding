module

public import FccHP.VerifierGates

/-! Prefix evaluation at every field point. A one-hot row implements addition of a known increment controlled by a witness bit. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

variable {p : ℕ} [Fact p.Prime]

def increment (x : Fin p) (i : Fin t) := (order p x)^i.val

def subtotal (w : Bits t) (x : Fin p) (k : ℕ) : ZMod p :=
  ∑ i : Fin t, if i.val < k then increment x i * message (ZMod p) w i else 0

theorem begin_zero (w : Bits t) (x : Fin p) : subtotal w x 0 = 0 := by
  simp [subtotal]

theorem update (w : Bits t) (x : Fin p) (i : Fin t) :
    subtotal w x (i.val+1) = subtotal w x i.val +
      (if w i then increment x i else 0) := by
  let f (j : Fin t) := increment x j * message (ZMod p) w j
  have e (j : Fin t) : (if j.val < i.val+1 then f j else 0) =
      (if j.val < i.val then f j else 0) + if j = i then f j else 0 := by
    by_cases eq : j = i
    · subst j; simp
    have e : j.val ≠ i.val := fun h => eq (Fin.ext h)
    simp [eq,show j.val < i.val+1 ↔ j.val < i.val by omega]
  unfold subtotal
  change (∑ j, if j.val < i.val+1 then f j else 0) = _
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp [f,message]

theorem finish (w : Bits t) (x : Fin p) :
    subtotal w x t = samples (order p) (message (ZMod p) w) x := by
  simp [subtotal,samples,value,increment]

def live (w : Bits t) (x : Fin p) (k : ℕ) (z : ZMod p) :=
  decide (subtotal w x k = z)

theorem live_step (w : Bits t) (x : Fin p) (i : Fin t) (z : ZMod p) :
    live w x (i.val+1) z =
      if w i then live w x i.val (z - increment x i) else live w x i.val z := by
  rw [live,update]
  cases h : w i <;> simp [live,eq_sub_iff_add_eq]
end FccHP.Verifier
