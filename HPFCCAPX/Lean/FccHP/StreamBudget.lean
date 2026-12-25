module

public import FccHP.StreamEmit

/-! A single polynomial controls the output length, both buffers, and all intermediate arithmetic. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

open NPComplete.CookLevin Polynomial

noncomputable def cost (x y : Term) :=
  budget x + budget x + (budget x + C 2) + y.poly (x.poly 0)

theorem cost_ok (x y : Term) (u a : Data) :
    let B := (cost x y).eval (pairBits u a).length
    let s := (budget x).eval (pairBits u a).length
    s+s+(answer x u a+2) ≤ B ∧
    ∀ j < answer x u a, y.charge u a (fun _ => j) ≤ B := by
  have m : u.length+a.length ≤ (pairBits u a).length := by rw [pairBits_length]; omega
  have b := Term.uniform u a x 0 (fun _ => 0) (fun _ => Nat.zero_le _)
  have c := (Term.val_le _ _ _ _).trans b
  have k := Term.val_le u a (fun _ => 0) x
  have l := budget_le x u a
  unfold answer
  simp only [cost,eval_add,eval_C]
  refine ⟨by omega,?_⟩
  intro j h
  have p := Term.uniform u a y (x.poly 0) (fun _ => j) (fun _ => h.le.trans c)
  exact p.trans ((increasing _ m).trans (Nat.le_add_left _ _))

theorem calc_loaded (x : Term) (hx : 6+width x < 100) (u a : Data) :
    Loaded u a ((budget x).eval (pairBits u a).length) ((calcTerm x).eval (input u a)) := by
  have p := in_spec u a
  have l := budget_le x u a
  have g := ready p ((Nat.le_add_right _ _).trans l)
  have h : Local 6 (fun _ => 2) (fun _ => 0) (prepare.eval (input u a)) := by
    rw [prepare_eq p]
    exact ⟨fun _ => by decide,fun _ => by simp [writeReg]⟩
  have z := Machine.correct x g h le_rfl hx ((Nat.le_add_left _ _).trans l)
  rw [calcTerm,eval_seq]
  exact g.keep z.frame le_rfl

theorem calc_bound (x : Term) (hx : 6+width x < 100) (u a : Data)
    (le : (budget x).eval (pairBits u a).length ≤ B) : ProgramBoundedIn B (input u a) (calcTerm x) := by
  have p := in_spec u a
  have l := (budget_le x u a).trans le
  have lo := (Nat.le_add_right _ _).trans l
  have h : Local 6 (fun _ => 2) (fun _ => 0) (prepare.eval (input u a)) := by
    rw [prepare_eq p]
    exact ⟨fun _ => by decide,fun _ => by simp [writeReg]⟩
  exact ⟨prep_bound p lo,(Machine.correct x (ready p lo) h le_rfl hx
    ((Nat.le_add_left _ _).trans l)).bounded⟩

theorem program_ok (x y : Term) (hx : 6+width x < 100) (hy : 9+width y < 100) (u a : Data) :
    let B := (cost x y).eval (pairBits u a).length
    let n := answer x u a
    ProgramBoundedIn B (input u a) (program x y) ∧
    Published (n+2) (framed (bit y u a) n) ((program x y).eval (input u a)) ∧ n+2 ≤ B := by
  obtain ⟨p,q⟩ := cost_ok x y u a
  obtain ⟨_,e,_⟩ := calc_ok x hx u a
  have g := emitted y hy (calc_loaded x hx u a) e p q
  refine ⟨⟨calc_bound x hx u a (by omega),g.1⟩,?_,by omega⟩
  rw [program,eval_seq]
  exact g.2

end FccHP.Stream
