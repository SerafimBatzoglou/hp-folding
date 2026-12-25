module

public import FccHP.RamProducer

/-! An actual TM0 score function and polynomial-time feasibility for unrestricted binary FCC witnesses. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

open NPComplete.CookLevin Scan.Program

def resultCode (v : Option ℕ) := encode (result v)

theorem resultCode_inj : Function.Injective resultCode := by
  intro x y h
  have p : result x = result y := encode_inj h
  cases x <;> cases y <;> simp_all [result]

theorem pair_inj : Function.Injective pair := by
  intro x y h
  obtain ⟨p,q⟩ := pairBits_inj (x := x.1) (w := x.2) (x' := y.1) (w' := y.2) h
  exact Prod.ext p q

noncomputable def scoreMachine :
    TM0ComputableInPolyTime pair resultCode (fun x => check x.1 x.2) :=
  TM0ComputableInPolyTime.congr_map (ea := pair) (f := fun x : Data × Data => answer verifier x.1 x.2)
    (eb := encode)
    (fun x => congrArg encode (Scan.Program.correct x.1 x.2 (fun _ => 0)))
    (machine verifier space)

def feasible (x : Data × Data) := ∃ k, check x.1 x.2 = some k

def test : Term := .op .lt (.num 0) verifier

theorem yes (u a : Data) : answer test u a = 1 ↔ feasible (u,a) := by
  simp only [answer,test,Term.eval,Op.apply,Scan.Program.correct,feasible]
  cases check u a <;> simp [flag,result]

theorem feasibility : InP pair feasible := by
  have fit : 6 + width test < 100 := by decide
  apply InP.of_boundedWhileDecider
  exact pairPreludeDecider (fun u : Data => u) (fun u a => feasible (u,a)) (calcTerm test) 6
    (fun n => (budget test).eval n) (budget test) (fun _ => le_rfl)
    ⟨by simp [prepare,ScanFree],scan_free _ _ _⟩
    (fun u a => (calc_ok test fit u a).1)
    (fun u a => by
      change (calcTerm test).eval (input u a) 6 = 1 ↔ _
      rw [(calc_ok test fit u a).2.1,yes])

theorem fcc :
    Nonempty (TM0ComputableInPolyTime pair resultCode (fun x => check x.1 x.2)) ∧
    InP pair feasible ∧
    (∀ u a k, check u a = some k → a.length ≤ 4*u.length ∧ k ≤ 6*u.length) ∧
    ∀ u k, (∃ a, check u a = some k) ↔ ∃ f : Fold (word u), f.score = k := by
  refine ⟨⟨scoreMachine⟩,feasibility,?_,exact_score⟩
  intro u a k e
  exact ⟨by rw [check_size u a k e]; omega,((Format.range u).2 a k e).2⟩

end FccHP.Machine
