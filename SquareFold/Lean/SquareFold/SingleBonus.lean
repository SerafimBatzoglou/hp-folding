module

public import SquareFold.FreeBill
public import SquareFold.SingleScan
public import SquareFold.SlotPrice

/-! The marked singleton correction in SLOTS §4. Pay it on its
own subproduct after deleting openings and possible shallow turns. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Tag
variable {s t : Finset ℤ} {x y : ℤ}

def lone (s t : Finset ℤ) := hits s t \ pairs s
def saved (s t : Finset ℤ) :=
  (inside s t (lone s t) (late t s)).filter fun p => p.1+p.2 ≠ -2

theorem lone_sub (s t : Finset ℤ) : lone s t ⊆ heads s :=
  Finset.sdiff_subset.trans (hits_sub _ _)

theorem saved_sub (s t : Finset ℤ) : saved s t ⊆ heads s ×ˢ heads t :=
  (Finset.filter_subset _ _).trans (inside_sub (lone_sub s t) (late_sub t s))

theorem lone_code (h : x ∈ lone s t) : code s t x = 3 := by
  obtain ⟨hit,no⟩ := Finset.mem_sdiff.mp h
  rcases Finset.mem_union.mp hit with a|b
  · simp only [Tag.code,no,(Finset.mem_filter.mp a).1,↓reduceIte]
  obtain ⟨z,p,rfl⟩ := Finset.mem_image.mp b
  exact (no (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).2).elim

theorem saved_extra (h : (x,y) ∈ saved s t) : points s t x y + 1 ≤ posted s t x y := by
  obtain ⟨mem,gap⟩ := Finset.mem_filter.mp h
  obtain ⟨p,a⟩ := Finset.mem_filter.mp mem
  obtain ⟨i,j⟩ := Finset.mem_product.mp p
  have no : x ∉ pairs s := (Finset.mem_sdiff.mp i).2
  change x+y ≠ -2 at gap
  change ¬Cuts.opens (heads s) (reflect (-1) (heads t)) (x,-1-y) at a
  have one : (x,y) ∉ secondCredit s t := fun e => Finset.disjoint_left.mp (late_dis t s) j
    (Finset.mem_product.mp (twice_sub _ _ (Finset.mem_sdiff.mp e).1)).2
  have two : (x,y) ∉ deep s t := fun e => no (deep_turn e).2.1
  have three : (x,y) ∉ shallow s t := fun e => gap (shallow_turn e).1
  have b : Tag.bonus (code s t x) (code t s y) = 2 := by
    rw [lone_code i]
    rcases late_tag j with e|e <;> rw [e] <;> decide
  simp only [posted,points,one,two,three,gap,no,a,b,false_and,and_false,↓reduceIte]
  omega

theorem saved_price (p : ℤ × ℤ) (hp : p ∈ heads s ×ˢ reflect (-1) (heads t)) :
    award s t p + token (plusLeft s t) p + token (plusRight s t) p + token (saved s t) p ≤
      actual s t p := by
  by_cases m : common p ∈ saved s t
  case neg => simpa only [token,m,↓reduceIte,add_zero] using posted_extra p hp
  have i := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  have l : common p ∉ plusLeft s t := fun k =>
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp k).1).2).2
      (Finset.mem_union_right _ i.2)
  have r : common p ∉ plusRight s t := fun k =>
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp k).1).1).2
      (Finset.mem_sdiff.mp i.1).1
  simp only [token,l,r,m,↓reduceIte,add_zero]
  obtain ⟨x,y⟩ := p
  have a : award s t (x,y) = points s t x (-1-y) := by
    simpa using award_eq s t x (-1-y)
  rw [a]
  exact saved_extra m

theorem saved_count (d : Disjoint (heads s) (reflect (-1) (heads t))) :
    let p := matrix s t
    let e := max 0 (((marks s t).card:ℤ)-p.f-(pairs s).card)
    (e-2)*p.j-e ≤ (saved s t).card := by
  intro p e
  let U := lone s t
  let V := late t s
  let P := inside s t U V
  have bound := inside_count d (lone_sub s t) (late_sub t s)
  have low : e ≤ (U.card:ℤ) := by
    have a := Finset.card_sdiff_add_card_inter (hits s t) (pairs s)
    have b := Finset.card_le_card (Finset.inter_subset_right (s₁ := hits s t) (s₂ := pairs s))
    have c := hits_card s t
    change max 0 (_-((both s t).card:ℤ)-_) ≤ ((hits s t \ pairs s).card:ℤ)
    omega
  have size : p.j = (V.card:ℤ) := by unfold V; rw [late_card]; rfl
  have hi : (P \ saved s t).card ≤ V.card := by
    have z : ∀ a ∈ P \ saved s t, a.1+a.2 = -2 := by
      intro a h
      obtain ⟨m,n⟩ := Finset.mem_sdiff.mp h
      exact of_not_not fun k => n (Finset.mem_filter.mpr ⟨m,k⟩)
    apply Finset.card_le_card_of_injOn Prod.snd
    · exact fun a h => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1).2
    intro a ha b hb eq
    exact Prod.ext (by have := z a ha; have := z b hb; omega) eq
  have sub : saved s t ⊆ P := Finset.filter_subset _ _
  have count := Finset.card_sdiff_add_card_eq_card sub
  have h : spare e V.card ≤ (P.card:ℤ) :=
    (spare_le (le_max_left _ _) (by omega) low le_rfl).trans bound
  rw [size]
  unfold spare at h
  linarith only [le_trans (le_max_right _ _) h,hi,count]

theorem saved_total (d : Disjoint (heads s) (reflect (-1) (heads t))) :
    (matrix s t).credit + supplement s t + (saved s t).card ≤
      ∑ p ∈ heads s ×ˢ reflect (-1) (heads t), actual s t p := by
  have a : longD s t ⊆ heads s := fun _ i => longHead i
  have b : freeD t s ⊆ heads t := fun _ i => freeHead i
  have c : freeD s t ⊆ heads s := fun _ i => freeHead i
  have f : longD t s ⊆ heads t := fun _ i => longHead i
  have z := Finset.sum_le_sum (s := heads s ×ˢ reflect (-1) (heads t))
    (fun p i => saved_price p i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    tally s t (saved_sub _ _),
    tally s t (show plusRight s t ⊆ _ from inside_sub c f),
    tally s t (show plusLeft s t ⊆ _ from inside_sub a b)] at z
  have p := enough s t d
  have l := inside_count d a b
  have r := inside_count d c f
  unfold plusLeft plusRight at z
  unfold supplement
  omega

end SquareFold.Units.Bonus
