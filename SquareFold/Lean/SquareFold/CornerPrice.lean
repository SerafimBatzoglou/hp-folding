module

public import SquareFold.CornerBill
public import SquareFold.TwinPrice

/-! Opposite full doubles form a disjoint matching. Retain its
cardinality g also in the number of unused Y doubles. -/
@[expose] public section
namespace SquareFold.Units
open Middle

theorem both_matching (s t : Finset ℤ) : (both t s).card ≤ (pairs s).card := by
  apply Finset.card_le_card_of_injOn (charge s 0)
  · intro x hx
    obtain ⟨a,_,b⟩ := Finset.mem_filter.mp hx
    have site := (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2
    have next := (Finset.mem_filter.mp b).2
    change charge s 0 x ∈ pairs s
    unfold charge
    rw [zero_sub]
    split
    · assumption
    rw [criterion,show -x-2+2= -x by omega]
    exact ⟨by rw [show -x-2= -(x+2) by omega]; exact next,site,‹_›⟩
  intro x hx y hy eq
  have a : x ∈ pairs t := (Finset.mem_filter.mp hx).2.1
  have b : y ∈ pairs t := (Finset.mem_filter.mp hy).2.1
  have := separate a b
  unfold charge at eq
  split_ifs at eq <;> omega

namespace Bonus

theorem corner_extra (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let u : ℤ := (longD s t).card
    cornerExtra q x y k l r p.m p.f p.g u ≤ supplement s t := by
  intro p l r u
  apply add_le_add
  · refine spare_le (by unfold u; omega) (le_max_left _ _) le_rfl (max_le (by omega) ?_)
    have h := free_count t s
    rw [marks_symm t s,← eq,← num] at h
    exact h
  apply spare_le (le_max_left _ _) (le_max_of_le_left p.hm)
  · apply max_le (by omega)
    have h : x-q+p.f+l ≤ ((freeD s t).card:ℤ)+u := by rw [nx,eq]; exact joint_count s t
    omega
  rw [sing]
  exact long_count t s

theorem corner_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    cornerPrice q x y k (p.A+p.n) (p.B+p.m) ≤ p.credit+supplement s t := by
  subst q
  intro p
  let q : ℤ := (marks s t).card
  let l := p.A+p.n
  let r := p.B+p.m
  let u : ℤ := (longD s t).card
  have a : p.n ≤ u := Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub s t))
  have b : u ≤ x := by rw [nx]; exact Int.ofNat_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have f : p.f ≤ x := by
    rw [nx]
    exact Int.ofNat_le.mpr (Finset.card_le_card (show both s t ⊆ pairs s from
      fun _ h => (Finset.mem_filter.mp h).2.1))
  have g : p.g ≤ x := by rw [nx]; exact Int.ofNat_le.mpr (both_matching s t)
  have c : p.f ≤ q-r := both_opposite s t
  have d : p.g ≤ q-l := by
    have bound := both_opposite t s
    rw [marks_symm t s] at bound
    exact bound
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have sx : 2*p.f+p.c+p.i+p.A = q := p.sizeX
  have sy : 2*p.g+p.d+p.j+p.B = q := p.sizeY
  have := p.ha
  have := p.hb
  have := p.hi
  have := p.hj
  have := p.hc
  have := p.hd
  unfold l r q at *
  unfold cornerPrice
  dsimp only
  refine le_trans (leastTo_le (j := p.n) p.hn (by omega)) ?_
  refine le_trans (leastOver_le nf (by omega)) ?_
  refine le_trans (leastTo_le (j := p.m) p.hm (by omega)) ?_
  refine le_trans (leastOver_le mg (by omega)) ?_
  exact add_le_add p.corner_bill (le_trans (leastOver_le a b) (corner_extra s t rfl num nx sing))

end Bonus
end SquareFold.Units
