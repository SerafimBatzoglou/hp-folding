module

public import FccHP.FormatProgram

/-! Approximation transfer for binary strings, including arbitrary lengths and invalid certificates. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

variable {b : ℕ} (h : 2 ≤ b) {R : ℚ} (r : 1 < R)

theorem transfer (s : Source) (p : s.guarantee b) (a : Data) :
    let u := s.val.pack
    let v := instanceMap h r u
    ∃ k, s.value (solutionMap h r u a) = some k ∧
      ∀ score, check v a = some score →
        (optimum (word v) : ℚ) ≤ forward b h R * score →
          ∀ y z, s.value y = some z → s.val.mode.near R k z := by
  dsimp only
  have e := (validate_iff _ s).mpr rfl
  simp only [instanceMap,solutionMap,e,word_letters,Source.recover]
  have g := (s.val.obj.encoded s.val.mode s.val.baseline s.property.2 h r s.property.1 p).2.2.2
  have test : check (letters (s.target h r)) a =
      (get (StepCode.size (s.target h r)) a).bind (StepCode.verify (s.target h r)) := by
    exact congrArg (fun w => (get (StepCode.size w) a).bind (StepCode.verify w))
      (word_letters _)
  rw [test]
  cases ha : get (StepCode.size (s.target h r)) a with
  | none =>
    refine ⟨_,(s.value_iff _ _).mpr ⟨_,rfl,s.property.2,rfl⟩,?_⟩
    intro score eq
    contradiction
  | some f =>
    refine ⟨_,(s.value_iff _ _).mpr ⟨_,rfl,(g f).1,rfl⟩,?_⟩
    intro score eq cmp y z valid
    obtain ⟨w,_,ok,rfl⟩ := (s.value_iff _ _).mp valid
    exact (g f).2 score eq cmp w ok

end FccHP.Format
