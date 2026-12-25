module

public import CubicHP.StackPrograms

/-! Evaluate fixed polynomials on unary counts and access word suffixes by index. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}

theorem Count.pow (a : Count k x n) (m : ℕ) : Count k x (fun u => n u ^ m) := by
  induction m with
  | zero => simpa using (Count.const k x 1)
  | succ m ih => exact (ih.mul a).congr fun _ => (pow_succ _ _).symm

theorem Count.eval (a : Count k x n) (P : Polynomial ℕ) :
    Count k x (fun u => P.eval (n u)) := by
  induction P using Polynomial.induction_on' with
  | add P Q b c => simpa only [eval_add] using b.add c
  | monomial i c =>
    simpa only [eval_monomial] using (Count.const k x c).mul (a.pow i)

theorem Fast.atStep {s : U → ℕ → Tape} {y : U → Tape} (a : Fast k x y) (n : U → ℕ) :
    Fast (tag k n) (fun v => argument x s v.1 v.2.val) (fun v => y v.1) :=
  (Advance.source k x n s).trans (a.pull Sigma.fst)

theorem Count.atStep {s : U → ℕ → Tape} (a : Count k x n) (m : U → ℕ) :
    Count (tag k m) (fun v => argument x s v.1 v.2.val) (fun v => n v.1) :=
  Fast.atStep (s := s) a m

theorem Fast.discard {y : U → Tape} (a : Fast k x y) (c : Count k x n) :
    Fast k x (fun u => (y u).drop (n u)) := by
  let s := fun u i => (y u).drop i
  apply Fast.fold (a := s) c
  · exact a.congr fun u => (List.drop_zero (l := y u)).symm
  · intro r
    obtain ⟨P,b⟩ := a.size r
    refine ⟨P,fun u e i _ => ?_⟩
    apply le_trans _ (b u e)
    simp [s]
  · apply (Advance.state k x n s).tail.congr
    intro v
    dsimp only [s]
    exact (show ((y v.1).drop v.2.val).tail = ((y v.1).drop v.2.val).drop 1 by
      cases (y v.1).drop v.2.val <;> rfl).trans List.drop_drop

end CubicHP.Machine.Stack
