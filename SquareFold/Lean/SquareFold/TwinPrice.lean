module

public import SquareFold.TwinCore

/-! Use the same fully marked and long double counts in the
matrix and in the two disjoint unmarked products. -/
@[expose] public section
namespace SquareFold.Units
open Middle

theorem both_opposite (s t : Finset ℤ) :
    ((both s t).card:ℤ) ≤ (marks s t).card - ((long t s).card + (longBoth t s).card:ℤ) := by
  have sub : both s t ⊆ marks s t ∩ otherMarks s t := by
    intro x h
    obtain ⟨a,_,b⟩ := Finset.mem_filter.mp h
    have m := (Finset.mem_filter.mp a).1
    refine Finset.mem_inter.mpr ⟨m,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,?_⟩⟩
    rw [show -x-2 = -(x+2) by omega]
    exact (Finset.mem_filter.mp b).2
  have := Finset.card_le_card sub
  have e := Finset.card_sdiff_add_card_inter (marks s t) (otherMarks s t)
  rw [one_direction] at e
  omega

namespace Bonus

theorem twin_spare (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let u : ℤ := (longD s t).card
    spare u (max 0 (y-q)) + spare (max 0 (x-q+p.f+l-u)) (max 0 (r-k)) ≤
      supplement s t := by
  intro p l r u
  apply add_le_add
  · refine spare_le (by unfold u; omega) (le_max_left _ _) le_rfl (max_le (by omega) ?_)
    have h := free_count t s
    rw [marks_symm t s] at h
    omega
  apply spare_le (le_max_left _ _) (le_max_left _ _)
  · apply max_le (by omega)
    have h : x-q+p.f+l ≤ ((freeD s t).card:ℤ)+u := by rw [nx,eq]; exact joint_count s t
    omega
  rw [sing]
  exact max_le (by omega) ((le_max_right _ _).trans (long_count t s))

theorem marked_prices (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    twinPrice q x y k l r ≤ 8*(p.credit+supplement s t) ∧
      (10 ≤ q ∧ 2 ≤ l ∧ 2 ≤ r → exactMarkPrice q x y k l r ≤ 8*(p.credit+supplement s t)) := by
  subst q
  intro p l r
  let q : ℤ := (marks s t).card
  let u : ℤ := (longD s t).card
  unfold twinPrice
  split
  case isFalse =>
    have h : q^2-3*q ≤ 2*p.credit := p.half
    have i : 0 ≤ supplement s t := add_nonneg (le_max_left _ _) (le_max_left _ _)
    rename_i small
    exact ⟨by linarith only [i,h],by intro big; omega⟩
  rename_i h
  have a : p.n ≤ u := Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub s t))
  have b : u ≤ x := by rw [nx]; exact Int.ofNat_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have c : p.f ≤ q-r := both_opposite s t
  have d : p.g ≤ q-l := by
    have bound := both_opposite t s
    rw [marks_symm t s] at bound
    exact bound
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have sx : 2*p.f+p.c+p.i+p.A = q := p.sizeX
  have sy : 2*p.g+p.d+p.j+p.B = q := p.sizeY
  have := p.hf
  have := p.hg
  have := p.ha
  have := p.hb
  have := p.hi
  have := p.hj
  have := p.hc
  have := p.hd
  have := p.hn
  have := p.hm
  have paid := mul_le_mul_of_nonneg_left (twin_spare s t rfl num nx sing) (show (0:ℤ) ≤ 8 by decide)
  have u0 : 0 ≤ u := by unfold u; omega
  have z : 8*(p.credit+supplement s t) = 8*p.credit+8*supplement s t := by ring
  rw [z]
  constructor
  · refine le_trans (leastTo_le (j := p.f) p.hf (by omega)) ?_
    refine le_trans (leastTo_le (j := u) u0 (by omega)) ?_
    unfold twinRow
    dsimp only
    refine add_le_add ?_ paid
    apply le_trans _ (p.twin_core h.2.1 h.2.2 d)
    apply twin_mono h.1 <;> unfold l r at * <;> omega
  intro big
  unfold exactMarkPrice
  refine le_trans (leastTo_le (j := p.f) p.hf (by omega)) ?_
  refine le_trans (leastTo_le (j := u) u0 (by omega)) ?_
  unfold exactMarkRow twinRow
  dsimp only
  rw [add_right_comm]
  refine add_le_add ?_ paid
  apply le_trans _ (p.exact_twin_core h.2.1 h.2.2 d)
  apply exact_mark_mono big.1 <;> unfold l r at * <;> omega

theorem twin_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    twinPrice q x y k (p.A+p.n) (p.B+p.m) ≤ 8*(p.credit+supplement s t) :=
  (marked_prices s t eq num nx sing).1

end Bonus
end SquareFold.Units
