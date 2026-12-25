module

public import FccHP.MixRegular

/-! A walk uses a fixed-length word of independent port labels. Count every marked traversal. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X I : Type} (P : Equiv.Perm (X × I)) (B : X × I → ℚ)

abbrev Path (I : Type) (n : ℕ) := Fin n → I

def hits : (n : ℕ) → X → Path I n → ℚ
  | 0, _, _ => 0
  | n+1, x, t => B (x,t 0) + hits n (P (x,t 0)).1 (fun j => t j.succ)

variable [Fintype I] [Nonempty I]

def first (n : ℕ) (x : X) := avg (hits P B n x)
def second (n : ℕ) (x : X) := energy (hits P B n x)

omit [Nonempty I] in
theorem peel {n : ℕ} (f : Path I (n+1) → ℚ) :
    avg f = avg (fun i => avg (fun s : Path I n => f (Fin.cons i s))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => I)),avg_prod]
  rfl

theorem first_step (n : ℕ) :
    first P B (n+1) = fun x => means B x + walk P (first P B n) x := by
  funext x
  rw [first,peel]
  simp only [hits,Fin.cons_zero,Fin.cons_succ,avg_add,avg_const]
  rfl

theorem second_step (n : ℕ) :
    second P B (n+1) = fun x => means (fun e => (B e)^2) x +
      2*means (fun e => B e * first P B n (P e).1) x + walk P (second P B n) x := by
  funext x
  rw [second,energy,peel]
  simp only [hits,Fin.cons_zero,Fin.cons_succ,add_sq,mul_assoc,avg_add,avg_scale,avg_const]
  rfl

end FccHP.Mix
