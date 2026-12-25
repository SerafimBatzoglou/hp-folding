module

public import FccHP.ThresholdSelect

/-! Encode witnesses of each exact rational threshold. No approximation property of the threshold circuits is required. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

namespace Problem
variable (P : Problem X) {lengths gates : Fin k → ℕ}

structure Plan (R : ℚ) (lengths gates : Fin k → ℕ) where
  C : ∀ i, Circuit (lengths i) (gates i)
  read : ∀ i, Bits (lengths i) → X
  sound : ∀ i b, (C i).accept b = true → P.wanted R i.val (read i b)
  complete : ∀ i y, P.wanted R i.val y → Yes (C i).accept

abbrev Answers (lengths : Fin k → ℕ) := ∀ i, Option (Bits (lengths i))

variable {P} (D : P.Plan R lengths gates)

def Plan.list (a : Answers lengths) :=
  (List.finRange k).map (fun i => (a i).map (D.read i))

def Plan.result (a : Answers lengths) := (D.list a).foldl P.select P.initial

theorem Plan.baseline (a : Answers lengths) :
    P.valid (D.result a) = true ∧ P.wins (D.result a) P.initial := by
  obtain ⟨h,g,_⟩ := P.scan (D.list a) P.initial P.ok
  exact ⟨h,g⟩

theorem Plan.success (a : Answers lengths) (r : 1 ≤ R) (i : Fin k) (b : Bits (lengths i))
    (e : a i = some b) (h : (D.C i).accept b = true) :
    P.mode.meets R (P.value P.initial) i.val (P.value (D.result a)) := by
  obtain ⟨v,p⟩ := D.sound i b h
  apply P.mode.improve (zero_le_one.trans r) p
  exact (P.scan (D.list a) P.initial P.ok).2.2 (D.read i b)
    (List.mem_map.mpr ⟨i,List.mem_finRange i,by simp [e]⟩) v

end Problem
end FccHP.Threshold
