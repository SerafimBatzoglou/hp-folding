module

public import SquareFold.WeightTrial
public import SquareFold.SlotPrice

/-! Leave exactly one head between the retained blocks. Pigeonhole
the central ranks against doubles that are not fully marked. -/
@[expose] public section
namespace SquareFold.Units.Arc
open Middle

variable {s t : Finset ℤ} {u v w : ℤ}

theorem central_head (s t : Finset ℤ) (u : ℤ) (n : ℕ) :
    let p := matrix s (reflect (-1) t)
    2*(n:ℤ)+2*(pairs s).card-(marks s (reflect (-1) t)).card+(p.A+p.n) < count s →
    ∃ v ∈ heads s, n ≤ slot (heads s) (u+1) v ∧
      slot (heads s) (u+1) v+n < count s ∧ (v ∈ pairs s → v+1 ∈ t) := by
  intro p size
  let T := reflect (-1) t
  have sub : both s T ⊆ pairs s := fun _ m => (Finset.mem_filter.mp m).2.1
  have bound : 2*n + (pairs s \ both s T).card < count s := by
    rw [Finset.card_sdiff_of_subset sub]
    have k := Bonus.long_capacity s (reflect (-1) t)
    dsimp only [matrix] at k
    dsimp only [p,matrix] at size
    have := Finset.card_le_card sub
    unfold T at this ⊢
    omega
  by_contra! bad
  have cov : Finset.Ico n (count s-n) ⊆
      (pairs s \ both s T).image (slot (heads s) (u+1)) := by
    intro i hi
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
    obtain ⟨v,m,e⟩ := cut (heads s) (u+1) (n := i) (by rw [card_heads]; omega)
    obtain ⟨a,b⟩ := bad v m (by omega) (by omega)
    refine Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨a,?_⟩,e⟩
    intro k
    have mark := (Finset.mem_filter.mp (Finset.mem_filter.mp k).2.2).2
    have j := reflected.mp mark
    exact b (by rwa [show -1 - -(v+2) = v+1 by omega] at j)
  have := (Finset.card_le_card cov).trans Finset.card_image_le
  rw [Nat.card_Ico] at this
  omega

theorem omit_one (a : v ∈ heads s) (_b : w ∈ heads s)
    (e : slot (heads s) (u+1) w = slot (heads s) (u+1) v + 1) :
    s.card ≤ (early s u w).card + (late s u v).card + mass s v := by
  have sub : late s u w ⊆ late s u v ∪ (s.filter fun z => rep s z = v) := by
    intro z m
    obtain ⟨p,t⟩ := Finset.mem_filter.mp m
    by_cases k : rep s z = v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨p,k⟩)
    obtain ⟨h,i⟩ := Finset.mem_filter.mp t
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨p,Finset.mem_filter.mpr ⟨h,?_⟩⟩)
    by_contra hn
    have := strict a ((flip k).mp hn)
    have := strict h i
    omega
  have z := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [mass_fiber a] at z
  have := both_sites s u w
  omega

end SquareFold.Units.Arc
