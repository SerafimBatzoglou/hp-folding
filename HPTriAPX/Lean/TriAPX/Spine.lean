module
public import TriAPX.RackCut

/-! Concatenation of alternating visits and connectors. Only consecutive
ends are allowed to coincide. The clock depends just on the lengths. -/
@[expose] public section
namespace TriAPX

structure Spine (n : ℕ) where
  nonempty : 0 < n
  piece : ∀ i, i < n → Route
  cut : ∀ i, 0 < i → i < n → Route
  ends : ∀ i a b, (cut i a b).start = (piece (i-1) (by omega)).finish ∧
    (cut i a b).finish = (piece i b).start
  pieces : ∀ i j h g z, (piece i h).visits z → (piece j g).visits z → i = j
  cuts : ∀ i j a b u v z, (cut i a b).visits z → (cut j u v).visits z → i = j
  touch : ∀ i j a b t z, (cut i a b).visits z → (piece j t).visits z →
    (j+1 = i ∧ z = (cut i a b).start) ∨ (j = i ∧ z = (cut i a b).finish)

namespace Spine
variable {n i j : ℕ} (S : Spine n)

def clock : (i : ℕ) → i < n → ℤ
  | 0, _ => 0
  | i+1, t => clock i (by omega) + (S.piece i (by omega)).len + (S.cut (i+1) (by omega) t).len

theorem clock_zero : S.clock 0 S.nonempty = 0 := rfl

theorem increment (a : 0 < i) (t : i < n) :
    S.clock i t = S.clock (i-1) (by omega) + (S.piece (i-1) (by omega)).len + (S.cut i a t).len := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem order (h : i < n) (g : j < n) (e : i < j) :
    S.clock i h + (S.piece i h).len ≤ S.clock j g := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [S.increment (by omega) g]
    have := (S.cut (j+1) (by omega) g).nonneg
    simp only [Nat.add_sub_cancel] at *
    rcases eq_or_lt_of_le (show i ≤ j by omega) with u|u
    · subst i; omega
    have := ih (by omega) u
    have := (S.piece j (by omega)).nonneg
    omega

theorem nonneg (h : i < n) : 0 ≤ S.clock i h := by
  cases i with
  | zero => exact le_refl _
  | succ i =>
    have e := S.order S.nonempty h (by omega)
    rw [S.clock_zero] at e
    have := (S.piece 0 S.nonempty).nonneg
    omega

theorem same_time (V : Spine n)
    (same : ∀ i t, (S.piece i t).len = (V.piece i t).len)
    (step : ∀ i h t, (S.cut i h t).len = (V.cut i h t).len)
    (i : ℕ) (t : i < n) : S.clock i t = V.clock i t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [clock,clock,ih,same,step]

structure Part (i : ℕ) (t : i < n) where
  path : Route
  start : path.start = (S.piece 0 S.nonempty).start
  finish : path.finish = (S.piece i t).finish
  len : path.len = S.clock i t + (S.piece i t).len
  trace : ∀ j, ∀ u : j < n, j ≤ i → ∀ x, 0 ≤ x → x ≤ (S.piece j u).len →
    path.atTime (S.clock j u+x) = (S.piece j u).atTime x
  cover : ∀ z, path.visits z →
    (∃ j, ∃ u : j < n, j ≤ i ∧ (S.piece j u).visits z) ∨
      (∃ j, ∃ a : 0 < j, ∃ b : j < n, j ≤ i ∧ (S.cut j a b).visits z)

def initial : S.Part 0 S.nonempty where
  path := S.piece 0 S.nonempty
  start := rfl
  finish := rfl
  len := by rw [S.clock_zero,zero_add]
  trace j _ e x _ _ := by
    obtain rfl := Nat.eq_zero_of_le_zero e
    rw [S.clock_zero,zero_add]
  cover _ h := Or.inl ⟨0,S.nonempty,le_rfl,h⟩

end Spine
end TriAPX
