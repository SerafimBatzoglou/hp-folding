module

public import FccHP.FormatTransfer

/-! Intrinsic ratio guarantee over binary competitors. No optimum oracle is an argument to either algorithm. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

theorem range (u : Data) :
    (∃ a, check u a = some (optimum (word u))) ∧
    ∀ a k, check u a = some k → k ≤ optimum (word u) ∧ k ≤ 6*u.length := by
  refine ⟨(exact_score _ _).mpr ⟨(best_exists _).choose,rfl⟩,?_⟩
  intro a k h
  obtain ⟨f,rfl⟩ := (exact_score _ _).mp ⟨a,h⟩
  have len : (hs (word u)).card ≤ u.length := by
    simpa [Idx,word] using Finset.card_le_univ (hs (word u))
  exact ⟨f.le_optimum,f.score_le.trans (Nat.mul_le_mul_left _ len)⟩

def good (u a : Data) (q : ℚ) :=
  ∃ k, check u a = some k ∧ ∀ y z, check u y = some z → (z:ℚ) ≤ q*k

theorem good_iff (u a : Data) (q : ℚ) : good u a q ↔
    ∃ k, check u a = some k ∧ (optimum (word u) : ℚ) ≤ q*k := by
  obtain ⟨⟨w,v⟩,mx⟩ := range u
  constructor
  · rintro ⟨k,e,g⟩
    exact ⟨k,e,g w _ v⟩
  rintro ⟨k,e,g⟩
  exact ⟨k,e,fun y z p => le_trans (by exact_mod_cast (mx y z p).1) g⟩

theorem factor {b : ℕ} (h : 2 ≤ b) {R : ℚ} (r : 1 < R)
    (s : Source) (p : s.guarantee b) (a : Data)
    (ok : good (instanceMap h r s.val.pack) a (forward b h R)) :
    ∃ k, s.value (solutionMap h r s.val.pack a) = some k ∧
      ∀ y z, s.value y = some z → s.val.mode.near R k z := by
  obtain ⟨k,e,g⟩ := transfer h r s p a
  obtain ⟨z,v,q⟩ := (good_iff _ _ _).mp ok
  exact ⟨k,e,g z v q⟩

end FccHP.Format
