module

public import SquareFold.SiteEntry

/-! Compare the true cap lengths of a pair with the arithmetic
tests in the price table. Crossing the padding rules out a short
gap in the corresponding direction. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Drawing SquareFold.Units
open Drawing.Opening (loss)

structure Match {w : Word} (b : Board w) (s t : Finset ℤ) (a c x y : ℤ) : Prop where
  left : Head s t a x b.hit
  right : Head t s c y b.right
  pos : 0 < gap x y
  far : gap x y < b.n
  odd : gap x y%2=1
  lifted : gap x y = gap a c ∨ gap x y = gap a c + b.n
  spare : 5-b.n ≤ gap a c ∧ gap a c ≤ b.n-5
  tails : 5-b.n ≤ gap (a+extra s a) (c+extra t c)

namespace Match
variable {w : Word} {b : Board w} {s t : Finset ℤ} {a c x y : ℤ}

theorem small (h : Match b s t a c x y) :
    (gap x y ≤ 3 → gap x y=gap a c) ∧
    (b.n-gap x y ≤ 3 → b.n-gap x y= -gap a c) := by
  have := h.spare
  have := h.lifted
  omega

theorem clear (h : Match b s t a c x y) :
    0 < gap (x+extra s a) (y+extra t c) ↔ ¬ overlap s t a c := by
  have := h.pos
  have := h.odd
  have := h.lifted
  have := h.small.1
  have := h.far
  unfold extra overlap gap at *
  split_ifs <;> simp_all only [and_true,and_false,or_false,or_true,not_false_eq_true,iff_true] <;> omega

theorem unit (h : Match b s t a c x y) : gap x y=1 ↔ a+c= -2 := by
  have := h.small.1
  have := h.lifted
  have := h.far
  unfold gap at *
  omega

theorem caps (h : Match b s t a c x y) :
    loss (b.n-gap x y) + loss (gap (x+extra s a) (y+extra t c)) =
    2*(capCost s t a c:ℤ) := by
  have := h.pos
  have := h.small
  have := h.lifted
  have := h.far
  have := h.tails
  rw [capCost,tip_add,tip_add]
  have l : extra s a = 0 ∨ extra s a = 2 := by unfold extra; split <;> simp
  have r : extra t c = 0 ∨ extra t c = 2 := by unfold extra; split <;> simp
  unfold loss gap at *
  split_ifs <;> omega

theorem outside (h : Match b s t a c x y) (m : Bool) :
    ∃ k : ℕ, Outside b x y k ∧ Replay.outsideCredit m 3 s t a c = 2*k := by
  unfold Replay.outsideCredit
  split
  · unfold Bonus.outside
    split
    · rename_i q
      have := h.far
      have := h.small.2
      have := b.even
      have := h.odd
      exact ⟨1,Or.inr ⟨rfl,by unfold gap at *; omega,h.left.front q.1,h.right.front q.2.1⟩,rfl⟩
    exact ⟨0,Or.inl rfl,rfl⟩
  exact ⟨0,Or.inl rfl,rfl⟩

end Match
end SquareFold.Sites
