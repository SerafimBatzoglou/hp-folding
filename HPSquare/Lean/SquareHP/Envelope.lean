module

public import SquareHP.RailMiddle

/-! One common bound for both rails and both columns of the trapping circuit. -/
@[expose] public section
namespace SquareHP.Wall
variable {S Z d l H N : ℤ} {t : ℕ → ℤ} {v : ℤ → Site} {p : Site}

structure Envelope (S Z d l : ℤ) (p : Site) : Prop where
  rough : -1200*Z ≤ p.1+l ∧ p.1+l ≤ S+1200*Z ∧ -1700*Z ≤ p.2 ∧ p.2 ≤ 1200*Z
  central : 2000*Z ≤ p.1+l → p.1+l ≤ S-2000*Z → 25*Z-146*d ≤ p.2 ∧ p.2 ≤ 125*Z+40*d

theorem Envelope.near (K : Scale S Z d l) (g : l ≤ 500*Z+54*d)
    (h : Box.dist p (0,-l) ≤ 1100*Z ∨ Box.dist p (S-l,0) ≤ 1100*Z) :
    Envelope S Z d l p := by
  have := K.positive
  have := K.small
  have := K.offset
  simp only [Box.dist] at h
  exact ⟨by omega,by intros; omega⟩

theorem High.envelope (R : High S Z d l H N t v) (K : Scale S Z d l)
    (g : l ≤ 500*Z+54*d) {i : ℤ} (a : 0 ≤ i) (b : i ≤ N) : Envelope S Z d l (v i) := by
  rcases le_total i (t 1) with h|h
  · exact .near K g (.inl (R.early K a h))
  rcases le_total (t 2) i with k|k
  · exact .near K g (.inr (R.late K k b))
  have := K.positive
  have := K.small
  have := R.level
  have := R.total
  have := R.central h k
  exact ⟨by omega,by intros; omega⟩

theorem Envelope.post (K : Scale S Z d l) (g : l ≤ 500*Z+54*d)
    (A : Chart) (r : Bool) {x y : Site}
    (h : Box.dist (A.map (pick r x y)) (0,-l) ≤ 23*d ∧
         Box.dist (A.map (pick r y x)) (S-l,0) ≤ 23*d) (w : p = x ∨ p = y) :
    Envelope S Z d l (A.map p) := by
  apply near K g
  have := K.positive
  have := K.small
  cases r <;> rcases w with rfl|rfl <;> simp only [pick, Bool.false_eq_true,↓reduceIte] at h <;> omega

end SquareHP.Wall
