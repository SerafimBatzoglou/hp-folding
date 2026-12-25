module

public import FccHP.SourceSize

/-! Finite approximation theorem over arbitrary machine-defined sources. Polynomial-time uniformity of the maps is separate. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

open Threshold
variable {P : Problem} (A : Algorithm P)

namespace Algorithm
variable {R : ℚ} (r : 1 < R)

theorem finite (h : P.valid u) :
    let v := A.instanceMap r u
    let g := A.solutionMap r u
    v.length ≤ (A.wordBound R).eval u.length ∧
    (∀ a, (g a).length ≤ A.length.eval u.length) ∧
    (∀ a, ∃ z, P.value (u,g a) = some z) ∧
    (∀ a, Format.good v a (forward A.b A.lower R) → P.good u (g a) R) ∧
    (∀ f : Fold (Format.word v), Allowed f (forward A.b A.lower R) →
      P.good u (g (List.ofFn (StepCode.emit _ (StepCode.record f)))) R) := by
  refine ⟨A.word_length r u,A.decoder_length r u,?_,A.ratio r h,?_⟩
  · intro a
    obtain ⟨z,e,_⟩ := A.transfer r h a
    exact ⟨z,e⟩
  intro f hf
  refine A.ratio r h _ ((Format.good_iff _ _ _).mpr ⟨f.score,?_,hf⟩)
  exact (Format.check_iff _ _ _).mpr ⟨_,rfl,StepCode.every f⟩

theorem factors (R : ℚ) (p : 1 < R) :
    1 < forward A.b A.lower R ∧ 1 < backward A.b A.lower R ∧
    backward A.b A.lower (forward A.b A.lower R) = R ∧
    forward A.b A.lower (backward A.b A.lower R) = R ∧
    ∀ q, R < q → forward A.b A.lower R < forward A.b A.lower q :=
  ⟨above _ _ p,Threshold.below _ _ p,forward_back _ _ p,back_forward _ _ p,fun _ q =>
    Threshold.increasing _ _ p q⟩

end Algorithm

end FccHP.Source
