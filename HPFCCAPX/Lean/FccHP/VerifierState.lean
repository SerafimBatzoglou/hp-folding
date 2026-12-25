module

public import FccHP.VerifierCircuit

/-! Register invariants and uniqueness from the gate equations, including arbitrary fan-out. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

namespace Circuit
variable (C : Circuit t n)

theorem registers (w : Bits t) (k : ℕ) (le : k ≤ n) (i : Fin n) (lt : i.val < k) :
    values w (C.build w k) (.inr i) = C.compute (values w (C.build w k)) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h : k < n := by omega
    have same : C.compute (values w (C.build w (k+1))) i =
        C.compute (values w (C.build w k)) i := by
      have eq := C.earlier_same w k h i (by omega)
      rw [compute,compute,eq _ (C.left_lt _),eq _ (C.right_lt _)]
    rw [same,C.changed w k h]
    split
    · rename_i e
      subst k
      rfl
    exact ih (by omega) (by omega)

def correct (a : Wire t n → Bool) := ∀ i, a (.inr i) = C.compute a i

theorem state_correct (w : Bits t) : C.correct (C.state w) :=
  fun i => C.registers w n le_rfl i i.isLt

theorem forced (a : Wire t n → Bool) (h : C.correct a) :
    a = C.state (a ∘ Sum.inl) := by
  let w := a ∘ Sum.inl
  have p (k : ℕ) (x : Wire t n) (e : ∀ j, x = .inr j → j.val < k) :
      a x = C.state w x := by
    induction k generalizing x with
    | zero =>
      cases x with
      | inl _ => rfl
      | inr j => exact False.elim ((Nat.not_lt_zero j.val) (e j rfl))
    | succ k ih =>
      cases x with
      | inl _ => rfl
      | inr i =>
        have l := e i rfl
        have q (y : Wire t n) (hy : earlier i y) : a y = C.state w y := by
          apply ih
          rintro j rfl
          change j.val < i.val at hy
          omega
        rw [h i,C.state_correct w i,compute,compute,q _ (C.left_lt i),q _ (C.right_lt i)]
  exact funext (fun x => p n x (fun j _ => j.isLt))

end Circuit
end FccHP.Verifier
