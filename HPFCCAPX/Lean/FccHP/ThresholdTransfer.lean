module

public import FccHP.ThresholdPlan

/-! Prefix recovery implies the target ratio against every feasible solution. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

namespace Problem
variable (P : Problem X) {lengths gates : Fin k → ℕ}

variable {P} (D : P.Plan R lengths gates)

theorem Plan.transfer (a : Answers lengths) (r : 1 ≤ R) (hk : 0 < k)
    (top : A ≤ R^k) (base : P.Good A P.initial)
    (recover : ∀ i, (∀ j ≤ i, Yes (D.C j).accept) →
      ∃ b, a i = some b ∧ (D.C i).accept b = true) :
    P.Good R (D.result a) := by
  obtain ⟨ok,better⟩ := D.baseline a
  refine ⟨ok,?_⟩
  intro y hy
  apply P.mode.guarantee r hk top (base.2 y hy)
    (P.mode.improve (zero_le_one.trans r) (P.mode.start _ _) better)
  intro i lt hit
  have pre : ∀ j ≤ (⟨i,lt⟩ : Fin k), Yes (D.C j).accept := by
    intro j hj
    exact D.complete j y ⟨hy,P.mode.fall r hit hj⟩
  obtain ⟨b,rw,h⟩ := recover ⟨i,lt⟩ pre
  exact D.success a r ⟨i,lt⟩ b rw h

def Reduction (P : Problem X) (R : ℚ) (exponent limit : ℕ) :=
  ∃ (word : Word) (decode : (ℕ → Site) → X),
    word.length ≤ limit ∧
    ∀ f : Fold word,
      P.valid (decode f.coord) = true ∧
      ∀ a b, Approx f a b → 2^exponent*a ≤ 2*b → P.Good R (decode f.coord)

theorem Plan.project (r : 1 ≤ R) (hk : 0 < k) (top : A ≤ R^k) (base : P.Good A P.initial)
    (h : Recovery D.C i j) :
    P.Reduction R i j := by
  obtain ⟨word,decode,sz,recov⟩ := h
  refine ⟨word,D.result ∘ decode,sz,?_⟩
  intro f
  refine ⟨(D.baseline _).1,?_⟩
  intro a b approx cost
  exact D.transfer _ r hk top base ((recov f).2 a b approx cost)

end Problem
end FccHP.Threshold
