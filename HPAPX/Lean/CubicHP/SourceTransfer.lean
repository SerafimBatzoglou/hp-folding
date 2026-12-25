module

public import CubicHP.SourceGateCount

/-! Use exactly the source approximation, verifier and value machine. No auxiliary threshold machines are assumed. -/
@[expose] public section
namespace CubicHP.Machine.Hardware

open BinarySource Threshold Ratios Amplify
variable {T : Task} (H : Hardware T) (A : T.Approximation)

def family (r : Factor) (x : T.Input) : Program A r x :=
  let v := precision A.B r
  fun j => H.circuit x (A.seed x) (length A x) (v+1) v j.val

noncomputable def compiler : Compiler A where
  program := H.family A
  exact _ x j z := H.exact x _ (Nat.succ_pos _) (Nat.succ_pos _) j.val z
  limit _ := H.budget A.bound
  gates _ x j := H.gates x A.bound _ _ _ j.val

def reduction : Maps T where
  ratio := ratioIso (Q threshold) 36 A.pos
  target r x := Direction.target (H.family A r x)
  solution r x := Direction.solution (H.family A r x) (source A x)

theorem correct : (H.reduction A).Correct := (H.compiler A).correct

theorem lengths (r : Factor) :
    ∃ p : Polynomial ℕ, ∀ x : T.Input,
      ((H.reduction A).target r x).length ≤ p.eval x.val.length ∧
      Bounded (Direction.hp ((H.reduction A).target r x)) (3*p.eval x.val.length) :=
  ⟨(H.compiler A).wordPoly r,fun x =>
    ⟨(H.compiler A).word_size r x,(H.compiler A).witness_size r x⟩⟩

include A in
/-- Existence of correct binary maps with polynomial lengths for every
    APX source, without extra circuit or padded machine assumptions. -/
theorem transfer :
    ∃ F : Maps T, F.Correct ∧ ∀ r, ∃ p : Polynomial ℕ, ∀ x : T.Input,
      (F.target r x).length ≤ p.eval x.val.length ∧
      Bounded (Direction.hp (F.target r x)) (3*p.eval x.val.length) := by
  obtain ⟨D⟩ := hardware A
  exact ⟨D.reduction A,D.correct A,D.lengths A⟩

/-- The open machine obligation is common to both objective directions. -/
theorem of_effective
    (eff : ∀ (U : Task) (B : U.Approximation) (D : Hardware U), (D.reduction B).Effective) :
    APXHard := by
  intro U B
  obtain ⟨D⟩ := hardware B
  exact ⟨D.reduction B,D.correct B,eff U B D⟩

end CubicHP.Machine.Hardware
