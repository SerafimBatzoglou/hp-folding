module

public import SquareFold.Orbit

/-! An unsplit even gap contributes 2 to the lower test and 4 to
the second test. The latter is only a test for exact short lengths.
There is no upper bound on the physical gap. -/
@[expose] public section
namespace SquareFold.Circle

structure Band (a b x : ℤ) : Prop where
  start : 0 ≤ a
  wider : a ≤ b
  floor : a ≤ x
  parity : a%2 = x%2
  one : a ≤ 1 → a = x
  exact : b ≤ 2 → b = x

namespace Band

variable {a b x d e y : ℤ}

theorem zero : Band 0 0 0 := ⟨le_rfl,le_rfl,le_rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem add (p : Band a b x) (q : Band d e y) : Band (a+d) (b+e) (x+y) := by
  obtain ⟨_,_,_,_,_,_⟩ := p
  obtain ⟨_,_,_,_,_,_⟩ := q
  constructor <;> omega

theorem point (p : Band a b x) : Rung.Layer.point a = Rung.Layer.point x := by
  obtain ⟨_,_,_,_,_,_⟩ := p
  unfold Rung.Layer.point
  split_ifs <;> omega

end Band

variable {n : ℕ} {a b g : Fin n → ℕ}

def Bands (a b g : Fin n → ℕ) : Prop := ∀ i, Band (a i) (b i) (g i)

namespace Bands

theorem pre_sum (h : Bands a b g) (i j : ℕ) (le : i ≤ j) :
    Band (pre a j - pre a i) (pre b j - pre b i) (pre g j - pre g i) := by
  induction j, le using Nat.le_induction with
  | base => simp only [sub_self]; exact .zero
  | succ j _ ih =>
    rw [pre,pre,pre,add_sub_right_comm,add_sub_right_comm (pre b j),add_sub_right_comm (pre g j)]
    apply ih.add
    split
    · exact h _
    exact .zero

theorem arc (h : Bands a b g) (i j : Fin n) :
    Band (dist a i j) (dist b i j) (dist g i j) := by
  unfold dist
  split
  · exact h.pre_sum _ _ ‹_›
  have l := h.pre_sum 0 j.val (Nat.zero_le _)
  simp only [pre.eq_1,sub_zero] at l
  exact (h.pre_sum i.val n i.isLt.le).add l

def Time {n : ℕ} (A B X : Fin n → ℤ) :=
  ∀ i j, A i < A j → Band (A j-A i) (B j-B i) (X j-X i)

theorem clock (h : Bands a b g) (r : Fin n) : Time (dist a r) (dist b r) (dist g r) := by
  intro i j lt
  rw [ordered_dist a a _ _ _ lt,ordered_dist a b _ _ _ lt,ordered_dist a g _ _ _ lt]
  exact h.arc i j

theorem Time.strict {A B X : Fin n → ℤ} (p : Time A B X)
    {i j : Fin n} (h : A i < A j) : X i < X j := by
  have := (p _ _ h).floor
  omega

end Bands
end SquareFold.Circle
