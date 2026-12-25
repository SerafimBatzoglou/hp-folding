module

public import FccHP.KeepRewind

/-! Recover the boundary after an unknown head displacement. The final gap is recorded as a unary prefix. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

variable (D : Device)

theorem fill (l r : Data) (n : ℕ) (p : l ≠ []) :
    Run D ⟨.back,buffered l n r⟩
      ⟨.stop,dropTape [] (l.reverse ++ (List.replicate n true ++ r))⟩
      (l.length+2+2*n) := by
  induction n generalizing r with
  | zero => exact returnStart D l r p
  | succ n ih =>
    have e : step (driver D) ⟨.back,buffered l (n+1) r⟩ =
        some ⟨.fill,hole l n r⟩ := by simp [step,driver,hole]
    have f : step (driver D) ⟨.fill,hole l n r⟩ =
        some ⟨.back,buffered l n (true::r)⟩ := by
      simp [step,driver,hole_head,hole_write]
    rw [List.replicate_succ',List.append_assoc _ [true],List.singleton_append,
      Nat.mul_succ,← Nat.add_assoc]
    exact stepsTo_cons _ e (stepsTo_cons _ f (ih (true::r)))

theorem unary (n : ℕ) : Format.unaries n = List.replicate n true ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Format.unaries,ih,List.replicate_succ,List.cons_append]

theorem finish (l a : Data) (n : ℕ) (p : l ≠ []) (q : D.Λ)
    (h : step D.M ⟨q,dropTape [] a⟩ = none) :
    Run D (wrapped D q (buffered l (n+1) a))
      ⟨.stop,dropTape [] (l.reverse ++ (Format.unaries n ++ a))⟩
      (l.length+2+2*n+2) := by
  have y : (buffered l (n+1) a).head = (dropTape [] a).head := rfl
  have e : step (driver D) (wrapped D q (buffered l (n+1) a)) =
      some ⟨.mark,hole l n a⟩ := by
    simp [step,driver,wrapped,y,step_eq_none_iff.mp h,hole]
  have f : step (driver D) ⟨.mark,hole l n a⟩ =
      some ⟨.back,buffered l n (false::a)⟩ := by
    simp [step,driver,hole_write]
  rw [unary,List.append_assoc _ [false],List.singleton_append]
  exact stepsTo_cons _ e (stepsTo_cons _ f (fill D l (false::a) n p))
end FccHP.Keep
