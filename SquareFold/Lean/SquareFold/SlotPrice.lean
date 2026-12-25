module

public import SquareFold.SlotScan
public import SquareFold.CornerPrice

/-! A hit outside a double is a long singleton. Count exactly the
long marks not taken up by long doubles. Condition the credit on g. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Middle

theorem long_capacity (s t : Finset ℤ) :
    let p := matrix s t
    ((longD s t).card:ℤ) ≤ (pairs s).card - ((marks s t).card:ℤ) + p.f + (p.A+p.n) := by
  intro p
  have sub : (hits s t \ pairs s) ∪ longD s t ⊆ long s t ∪ longBoth s t := by
    intro z h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
      rcases Finset.mem_union.mp a with a|a
      · obtain ⟨m,i⟩ := Finset.mem_filter.mp a
        exact Finset.mem_union_left _ (solo_sub (Finset.mem_filter.mpr ⟨m,i,b⟩))
      obtain ⟨j,u,rfl⟩ := Finset.mem_image.mp a
      exact (b (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).2).elim
    exact long_first_iff.mpr (Finset.mem_filter.mp h).2
  have dis : Disjoint (hits s t \ pairs s) (longD s t) :=
    Finset.disjoint_left.mpr fun _ a b =>
      (Finset.mem_sdiff.mp a).2 (Finset.mem_filter.mp b).1
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint dis] at h
  have := Finset.card_sdiff_add_card_inter (hits s t) (pairs s)
  have := Finset.card_le_card (Finset.inter_subset_right (s₁ := hits s t) (s₂ := pairs s))
  have := hits_card s t
  simp only [p,matrix]
  omega

theorem slot_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    0 ≤ p.g ∧ p.g ≤ min x (min (q-(p.A+p.n)) (q/2)) ∧
    trialBill q x y k (p.A+p.n) (p.B+p.m) p.g ≤ p.credit+supplement s t := by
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
  have up : u ≤ x-((marks s t).card:ℤ)+p.f+(p.A+p.n) := by
    rw [nx]
    exact long_capacity s t
  refine ⟨p.hg,by omega,?_⟩
  unfold trialBill
  dsimp only
  refine le_trans (leastTo_le (j := p.n) p.hn (by omega)) ?_
  refine le_trans (leastOver_le (j := p.f) (by omega) (by omega)) ?_
  refine le_trans (leastOver_le (j := p.m) (by have := p.hm; omega) (by omega)) ?_
  split
  · omega
  exact add_le_add p.corner_bill (le_trans (leastOver_le a (by omega)) (corner_extra s t rfl num nx sing))

theorem fast_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    fastPrice q x y k (p.A+p.n) (p.B+p.m) ≤ 8*(p.credit+supplement s t) := by
  intro p
  have a := marked_prices s t eq num nx sing
  unfold fastPrice
  split
  · exact a.2 ‹_›
  exact a.1

end SquareFold.Units.Bonus
