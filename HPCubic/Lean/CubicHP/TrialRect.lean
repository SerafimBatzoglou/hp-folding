module

public import CubicHP.TrialFacts

/-! Rectangle, pool and short-gap inferences for the proof search. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan.Chain.Trial

variable {n s : ℕ} (t : Trial n s)

theorem rect {m j z : ℕ} (p : m < j) (q : j ≤ n) (u : n < 11 ∨ 1 < j)
    (score : t.v j ≤ t.v m + z) :
    t.b j ≤ t.b m + Rect.sites z ∨ t.e j + 6 ≤ t.e (j-1) + 3*Rect.supply z := by
  have := Rect.mono (by omega : t.v j - t.v m ≤ z)
  have := t.step (by omega : 0 < j) q u
  have := t.single p q
  omega

theorem singleD (r m j a b : ℕ) (x : t.R 1 m j a) (y : t.R 2 j (j-1) b)
    (h : decide (m < j ∧ j ≤ n ∧ (n < 11 ∨ 1 < j) ∧
      3*Rect.supply (a-1024)+b < 1030 ∧ Rect.sites (a-1024)+1024 ≤ r) = true) :
    t.R 0 m j r := by
  obtain ⟨p,q,u,h'⟩ := of_decide_eq_true h
  simp only [R,fieldAt] at x y ⊢
  have := t.rect (z := a-1024) p q u (by omega)
  omega

theorem singleE (r m j a b : ℕ) (x : t.R 1 m j a) (y : t.R 0 j m b)
    (h : decide (m < j ∧ j ≤ n ∧ (n < 11 ∨ 1 < j) ∧
      Rect.sites (a-1024)+b < 1024 ∧ 3*Rect.supply (a-1024)+1018 ≤ r) = true) :
    t.R 2 (j-1) j r := by
  obtain ⟨p,q,u,h'⟩ := of_decide_eq_true h
  simp only [R,fieldAt] at x y ⊢
  have := t.rect (z := a-1024) p q u (by omega)
  omega

theorem singleV (r m j a b : ℕ) (x : t.R 0 j m a) (y : t.R 2 j (j-1) b)
    (h : decide (m < j ∧ j ≤ n ∧ (n < 11 ∨ 1 < j) ∧
      Rect.sites (1023-r)+a < 1024 ∧ 3*Rect.supply (1023-r)+b < 1030) = true) :
    t.R 1 j m r := by
  obtain ⟨p,q,u,h'⟩ := of_decide_eq_true h
  simp only [R,fieldAt] at x y ⊢
  by_contra! bad
  have := t.rect (z := 1023-r) p q u (by have := t.order p q; omega)
  omega

theorem closeR (r m i j a b c d : ℕ) (x : t.R 0 i m a) (y : t.R 0 i j b)
    (z : t.R 0 j i c) (w : t.R 2 j (j-1) d)
    (h : decide (m < i ∧ i < j ∧ j ≤ n ∧ a ≤ 1022 ∧ b ≤ 1027 ∧
      3*(b-1024+1)+d < 1030 ∧ c ≤ r+(if 3*(b-1024+2)+d < 1030 then 4 else 2)) = true) :
    t.R 1 j m r := by
  obtain ⟨p,q,u,h'⟩ := of_decide_eq_true h
  simp only [R,fieldAt] at x y z w ⊢
  have := t.step (show 0 < j by omega) u (.inr (by omega))
  have g := t.close p q u (by omega) (by omega) (by omega)
  dsimp only at g
  split_ifs at * <;> omega

theorem pooled {m i j z : ℕ} (p : m < i) (q : i < j) (u : j ≤ n) (o : n < 11 ∨ 1 < i)
    (score : t.v j - t.v m + 3*(t.b j - t.b i) ≤ z) :
    t.b i ≤ t.b m + Rect.sites z ∨
      t.e j + 6*(j-i+1) + 2*t.w j ≤ t.e (i-1) + 2*t.w i + 3*Rect.supply z := by
  have := Rect.mono score
  have g := t.pool p q u o
  dsimp only at g
  omega

def both (a b : ℕ) := a-1024 + 3*(b-1024)

theorem poolE (r m i j a b c d : ℕ) (x : t.R 1 m j a) (y : t.R 0 i j b)
    (z : t.R 0 i m c) (w : t.R 3 j i d)
    (h : decide (m < i ∧ i < j ∧ j ≤ n ∧ (n < 11 ∨ 1 < i) ∧
      Rect.sites (both a b)+c < 1024 ∧
      3*Rect.supply (both a b)+2*d ≤ 1024+r+6*(j-i+1)) = true) : t.R 2 (i-1) j r := by
  obtain ⟨p,q,u,o,h'⟩ := of_decide_eq_true h
  simp only [R,fieldAt] at x y z w ⊢
  have := t.pooled (z := both a b) p q u o (by unfold both; omega)
  omega

theorem poolD (r m i j a b c d : ℕ) (x : t.R 1 m j a) (y : t.R 0 i j b)
    (z : t.R 2 j (i-1) c) (w : t.R 3 j i d)
    (h : decide (m < i ∧ i < j ∧ j ≤ n ∧ (n < 11 ∨ 1 < i) ∧
      3*Rect.supply (both a b)+c+2*d < 3072+6*(j-i+1) ∧
      Rect.sites (both a b)+1024 ≤ r) = true) : t.R 0 m i r := by
  obtain ⟨p,q,u,o,h'⟩ := of_decide_eq_true h
  simp only [R,fieldAt] at x y z w ⊢
  have := t.pooled (z := both a b) p q u o (by unfold both; omega)
  omega

theorem poolV (r m i j a b c d : ℕ) (x : t.R 0 i j a) (y : t.R 0 i m b)
    (z : t.R 2 j (i-1) c) (w : t.R 3 j i d)
    (h : decide (m < i ∧ i < j ∧ j ≤ n ∧ (n < 11 ∨ 1 < i) ∧
      3*Rect.supply (1023-r+3*(a-1024))+c+2*d < 3072+6*(j-i+1) ∧
      Rect.sites (1023-r+3*(a-1024))+b < 1024) = true) : t.R 1 j m r := by
  obtain ⟨p,q,u,o,h'⟩ := of_decide_eq_true h
  simp only [R,fieldAt] at x y z w ⊢
  by_contra! bad
  have := t.pooled (z := 1023-r+3*(a-1024)) p q u o (by omega)
  omega

theorem poolG (r m i j a b c d : ℕ) (x : t.R 1 m j a) (y : t.R 0 i m b)
    (z : t.R 2 j (i-1) c) (w : t.R 3 j i d)
    (h : decide (m < i ∧ i < j ∧ j ≤ n ∧ (n < 11 ∨ 1 < i) ∧
      3*Rect.supply (a-1024+3*(1023-r))+c+2*d < 3072+6*(j-i+1) ∧
      Rect.sites (a-1024+3*(1023-r))+b < 1024) = true) : t.R 0 j i r := by
  obtain ⟨p,q,u,o,h'⟩ := of_decide_eq_true h
  simp only [R,fieldAt] at x y z w ⊢
  by_contra! bad
  have := t.pooled (z := a-1024+3*(1023-r)) p q u o (by omega)
  omega

end CubicHP.Ratio.LocalPlan.Chain.Trial
