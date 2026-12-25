module

public import FccHP.ScanLoops

/-! A single closed expression returns zero for rejection and one plus the score on success. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data}

open Term
namespace Program

def verifier := times legal (plus (num 1) (grid contact))

def result (v : Option ℕ) : ℕ := match v with
  | none => 0
  | some k => k+1

theorem correct (u a : Data) (e : Env) :
    verifier.eval u a e = result (check u a) := by
  have bit : legal.eval u a e = 1 ∨ legal.eval u a e = 0 := by
    rw [legal,both,eval,Op.apply,flag]
    split <;> simp
  rw [verifier,times,eval,Op.apply,plus,eval,Op.apply,eval,contacts,← exact_eval,evaluate]
  simp only [← accepted u a e]
  rcases bit with v|v <;> simp [v,result,add_comm]

theorem resources : ∃ p : Polynomial ℕ, ∀ u a : Data,
    verifier.eval u a (fun _ => 0) = result (check u a) ∧
    verifier.charge u a (fun _ => 0) ≤ p.eval (u.length+a.length) :=
  ⟨verifier.poly 0,fun u a => ⟨correct u a _,uniform u a _ _ _ (fun _ => Nat.zero_le _)⟩⟩

end Program

end FccHP.Scan
