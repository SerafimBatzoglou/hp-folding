module

public import FccHP.RamLoad

/-! A uniform polynomial budget for each fixed program on the library pair encoding. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

open NPComplete.CookLevin Polynomial

def calcTerm (z : Term) : Program := .seq prepare (compile (fun _ => 2) 6 z)

def answer (z : Term) (u a : Data) := z.eval u a (fun _ => 0)

noncomputable def budget (z : Term) : Polynomial ℕ := C 5 * X + C 101 + z.poly 0

theorem increasing (p : Polynomial ℕ) (h : i ≤ n) : p.eval i ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => simp only [eval_add]; exact Nat.add_le_add a b
  | monomial j v =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem budget_le (z : Term) (u a : Data) :
    pairPreludeBound (pairBits u a).length + z.charge u a (fun _ => 0) ≤
      (budget z).eval (pairBits u a).length := by
  have h := Term.uniform u a z 0 (fun _ => 0) (fun _ => Nat.zero_le _)
  have m := increasing (z.poly 0) (show u.length+a.length ≤ (pairBits u a).length by
    rw [pairBits_length]; omega)
  simp only [budget,eval_add,eval_mul,eval_C,eval_X,pairPreludeBound]
  exact Nat.add_le_add_left (h.trans m) _

theorem calc_ok (z : Term) (hz : 6 + width z < 100) (u a : Data) :
    let b := (budget z).eval (pairBits u a).length
    ProgramBoundedIn b (input u a) (calcTerm z) ∧
    (calcTerm z).eval (input u a) 6 = answer z u a ∧
    100 + answer z u a ≤ b := by
  have p := in_spec u a
  have l := budget_le z u a
  have lo := (Nat.le_add_right _ _).trans l
  have h : Local 6 (fun _ => 2) (fun _ => 0) (prepare.eval (input u a)) := by
    rw [prepare_eq p]
    exact ⟨fun _ => by decide,fun _ => by simp [writeReg]⟩
  have v := correct z (ready p lo) h le_rfl hz ((Nat.le_add_left _ _).trans l)
  refine ⟨⟨prep_bound p lo,v.bounded⟩,?_,?_⟩
  · rw [calcTerm,eval_seq]; exact v.value
  exact (Nat.add_le_add (by simp [pairPreludeBound]) (Term.val_le _ _ _ _)).trans l

end FccHP.Machine
