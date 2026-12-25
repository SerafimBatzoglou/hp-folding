module

public import SquareFold.SparePrice

/-! Every hit long first site lies on a long double or leaves a
double free. Count the two disjoint extra products together. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Middle

theorem joint_count (s t : Finset ℤ) :
    let p := matrix s t
    ((pairs s).card:ℤ) - (marks s t).card + p.f + (p.A+p.n) ≤
      (freeD s t).card + ((longD s t).card:ℤ) := by
  intro p
  have sub : long s t ∪ longBoth s t ⊆ longD s t ∪ (hits s t \ pairs s) := by
    intro x h
    obtain ⟨a,b⟩ := long_first_iff.mp h
    by_cases i : x ∈ pairs s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,a,b⟩)
    refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_,i⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,fun e => b (start e)⟩)
  have ds : Disjoint (long s t) (longBoth s t) :=
    (both_long s t).symm.mono_right (full_sub _ _)
  have z := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint ds] at z
  have e := Finset.card_sdiff_add_card_inter (pairs s) (hits s t)
  have j := Finset.card_sdiff_add_card_inter (hits s t) (pairs s)
  rw [Finset.inter_comm] at j
  have := hits_card s t
  simp only [p,matrix,freeD]
  omega

theorem trade_line {a b s : ℤ} (pa : 0 ≤ a) (lo : 0 ≤ s)
    (hi : s ≤ 8*(b-1)) : s*(a-1) ≤ 8*spare a b + 8 := by
  have g : 0 ≤ spare a b := le_max_left _ _
  rcases pa.eq_or_lt with h|h
  · rw [← h] at g ⊢
    linarith only [lo,g]
  have := mul_le_mul_of_nonneg_right hi (show 0 ≤ a-1 by omega)
  unfold spare
  linarith only [this,le_max_right 0 (a*b-a-b)]

theorem trade_given (s t : Finset ℤ) {q x y k d w z : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : (matrix s t).B+(matrix s t).m-k ≤ ((longD t s).card:ℤ))
    (pos : 0 ≤ z) (zw : z ≤ w) (wd : w ≤ d) (wy : w ≤ 8*(y-q-1)) :
    let p := matrix s t
    let l := p.A+p.n
    z ≤ max 0 (8*(p.B+p.m-k-1)) →
      w*(l-1) + z*(x-q+l-1) - 16 ≤ d*p.A + 8*supplement s t := by
  intro p l lim
  have ey : y-q ≤ (freeD t s).card := by
    have h := free_count t s
    rw [marks_symm t s] at h
    omega
  have by' : p.B+p.m-k ≤ (longD t s).card := sing
  have left := trade_line (a := (longD s t).card) (b := (freeD t s).card)
    (by omega) (pos.trans zw) (by omega)
  have right : z*(((freeD s t).card:ℤ)-1) ≤
      8*spare (freeD s t).card (longD t s).card+8 := by
    by_cases e : z = 0
    · rw [e,zero_mul]
      unfold spare
      omega
    exact trade_line (by omega) pos (by omega)
  have e : x-q+p.f+l ≤ ((freeD s t).card:ℤ) + (longD s t).card := by
    rw [eq,nx]
    exact joint_count s t
  have n : p.n ≤ ((longD s t).card:ℤ) := Int.ofNat_le.mpr (longBoth_sub s t |> Finset.card_le_card)
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have extra := mul_le_mul_of_nonneg_left (show x-q+p.n+l ≤
    ((freeD s t).card:ℤ)+(longD s t).card by omega) pos
  unfold l supplement at *
  linarith only [extra,left,right,mul_le_mul_of_nonneg_left n (sub_nonneg.mpr zw),
    mul_le_mul_of_nonneg_right wd p.ha]

theorem trade_bonus (s t : Finset ℤ) {q x y k d w z : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card)
    (pos : 0 ≤ z) (zw : z ≤ w) (wd : w ≤ d) (wy : w ≤ 8*(y-q-1)) :
    let p := matrix s t
    let l := p.A+p.n
    z ≤ 8*(p.B+p.m-k-1) →
      w*(l-1) + z*(x-q+l-1) - 16 ≤ d*p.A + 8*supplement s t := by
  intro p l lim
  refine trade_given s t eq num nx ?_ pos zw wd wy (le_max_of_le_right lim)
  rw [sing]
  exact (le_max_right _ _).trans (long_count t s)

end SquareFold.Units.Bonus
