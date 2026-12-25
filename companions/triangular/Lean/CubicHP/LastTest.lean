module

public import CubicHP.Graded
import Mathlib.Tactic.Ring.Basic

/-! An accepting answer at the last feasible test gives the
    requested ratio for either orientation, including optimum zero. -/
@[expose] public section
namespace CubicHP.Threshold.Instance

variable {W : Type} {D : Instance W} {A J u v : ℕ}

theorem ceiling (seed : D.ratio A 1 D.seed) (enough : v^J*A ≤ u^J)
    (x : W) (hx : D.feasible x = true) :
    if D.maximize then v^J*D.value x ≤ u^J*D.value D.seed
    else v^J*D.value D.seed ≤ u^J*D.value x := by
  have h := seed.2 x hx
  have aux {a b : ℕ} (k : 1*a ≤ A*b) : v^J*a ≤ u^J*b := by
    rw [one_mul] at k
    exact (Nat.mul_le_mul_left _ k).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ enough)
  cases e : D.maximize <;> simp only [e,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> exact aux h

theorem quality (pv : 0 < v) (vu : v ≤ u) {k : ℕ} {y : W}
    (ok : D.test u v k y = true)
    (next : ∀ x, D.feasible x = true →
      if D.maximize then v^(k+1)*D.value x ≤ u^(k+1)*D.value D.seed
      else v^(k+1)*D.value D.seed ≤ u^(k+1)*D.value x) : D.ratio u v y := by
  obtain ⟨fy,t⟩ := (D.test_iff ..).mp ok
  refine ⟨fy,fun x hx => ?_⟩
  have h := next x hx
  cases e : D.maximize <;> simp only [e,Bool.false_eq_true,↓reduceIte] at t h ⊢
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) (pv.trans_le vu))
    calc
      _ = v*(u^k*D.value y) := by ring
      _ ≤ v*(v^k*D.value D.seed) := Nat.mul_le_mul_left _ t
      _ = v^(k+1)*D.value D.seed := by ring
      _ ≤ u^(k+1)*D.value x := h
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) pv)
    calc
      _ = v^(k+1)*D.value x := by ring
      _ ≤ u^(k+1)*D.value D.seed := h
      _ = u*(u^k*D.value D.seed) := by ring
      _ ≤ u*(v^k*D.value y) := Nat.mul_le_mul_left _ t
      _ = _ := by ring

theorem last_exists (pv : 0 < v) (vu : v ≤ u) (seed : D.ratio A 1 D.seed)
    (pos : 0 < J) (enough : v^J*A ≤ u^J) :
    ∃ k : Fin J, (∀ i ≤ k, ∃ x, D.test u v i.val x = true) ∧
      ∀ y, D.test u v k.val y = true → D.ratio u v y := by
  classical
  let S := Finset.univ.filter (fun i : Fin J => ∃ x, D.test u v i.val x = true)
  have first : (⟨0,pos⟩ : Fin J) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.seed,?_⟩
    simp [D.test_iff,seed.1]
  have nonempty : S.Nonempty := ⟨_,first⟩
  let k := S.max' nonempty
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp (S.max'_mem nonempty)).2
  refine ⟨k,fun i hi => ⟨x,D.mono vu pv hi hx⟩,fun y hy => quality pv vu hy ?_⟩
  intro z hz
  by_cases last : k.val+1 = J
  · rw [last]
    exact ceiling seed enough z hz
  have no : D.test u v (k.val+1) z ≠ true := by
    intro h
    let j : Fin J := ⟨k.val+1,by omega⟩
    have le : j ≤ k := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,h⟩)
    exact Nat.not_succ_le_self k.val le
  rw [Ne,D.test_iff] at no
  cases e : D.maximize <;> simp [hz,e] at no ⊢ <;> exact no.le

end CubicHP.Threshold.Instance
