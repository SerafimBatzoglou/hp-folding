module

public import FccHP.TableShift

/-! Consistency of any projection across two independently decoded tables. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

variable {C : Type} [Fintype C] [DecidableEq C]

def projection (π : C → A) (f : Answers C) (g : Answers A) :=
  avg (fun x => shift f (x ∘ π) (g x))

theorem projection_exact (π : C → A) (i : C) :
    projection π (eval i) (eval (π i)) = 0 := by
  have p (x : A → Bit) : shift (eval i) (x ∘ π) (eval (π i) x) = 0 :=
    shift_exact i (x ∘ π)
  simp only [projection,p,avg_const]

theorem projection_cost (π : C → A) (f : Answers C) (g : Answers A) (i : C) (j : A) :
    gap (π i) j ≤ 2*error f i + projection π f g + error g j := by
  have p (x : A → Bit) : err (x (π i)) (x j) ≤
      2*error f i + shift f (x ∘ π) (g x) + err (x j) (g x) := by
    have t := err_triangle (x (π i)) (g x) (x j)
    rw [err_comm (g x) (x j)] at t
    exact t.trans (add_le_add (shift_cost f i (x ∘ π) (g x)) le_rfl)
  simpa only [avg_add,avg_const,gap,projection,error] using avg_le p

theorem projects (π : C → A) (d : C) (e : A) {f : Answers C} {g : Answers A}
    (p : Pass f) (q : Pass g) (h : projection π f g < 1/64) :
    π (decode d f) = decode e g := by
  by_contra bad
  have s := projection_cost π f g (decode d f) (decode e g)
  rw [half _ _ bad] at s
  linarith [decode_ok d p, decode_ok e q]

end FccHP.Table
