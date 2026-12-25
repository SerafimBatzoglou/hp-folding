module

public import CubicHP.CheckMachines

/-! Expose both remaining machine obligations for this route. Separate executable maps from noncomputable polynomial witnesses. -/
@[expose] public section
namespace CubicHP.Machine

open NPComplete.CookLevin BinarySource Ratios Amplify Sim
variable {T : Task} {A : T.Approximation}

def programs (H : Checks A) (r : Factor) (x : T.Input) : Program A r x :=
  fun j => (H r j).circuit x

def maps (H : Checks A) : Maps T where
  ratio := ratioIso (Q threshold) 36 A.pos
  target r x := Direction.target (programs H r x)
  solution r x := Direction.solution (programs H r x) (source A x)

theorem correct (H : Checks A) : (maps H).Correct := (fromChecks H).correct

theorem lengths (H : Checks A) (r : Factor) :
    ∃ p : Polynomial ℕ, ∀ x : T.Input,
      ((maps H).target r x).length ≤ p.eval x.val.length ∧
      Bounded (Direction.hp ((maps H).target r x)) (3*p.eval x.val.length) :=
  ⟨(fromChecks H).wordPoly r,fun x =>
    ⟨(fromChecks H).word_size r x,(fromChecks H).witness_size r x⟩⟩

theorem threshold_implication
    (make : ∀ (U : Task) (B : U.Approximation), Checks B)
    (effective : ∀ (U : Task) (B : U.Approximation), (maps (make U B)).Effective) :
    APXHard :=
  fun U B => ⟨maps (make U B),correct _,effective U B⟩

end CubicHP.Machine
