module

public import SquareFold.TagPrice

/-! Compare a nonoverlapping pair with the ordinary and outside-cap
prices. Both coordinates again increase along their own arms. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Tag

variable {s t : Finset ℤ} {x y : ℤ}

theorem good_tag (h : x ∈ good s t) : full (code s t x) ∨ longFirst (code s t x) :=
  (Finset.mem_union.mp h).imp full_tag long_tag

theorem ordinary_one {O : Finset (ℤ × ℤ)} (h : (x,y) ∈ firstCredit s t O) :
    one (code s t x) (code t s y) := by
  rcases Finset.mem_union.mp h with a|b
  · obtain ⟨i,j⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp a).1
    exact Or.inl ⟨first_tag i,first_tag j⟩
  have e := keptRest_sub _ _ _ b
  simp only [rest,Finset.mem_union,Finset.mem_product] at e
  rcases e with ((⟨i,j⟩|⟨i,j⟩)|⟨i,j⟩)
  · exact Or.inr (Or.inl ⟨late_tag i,good_tag j⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨good_tag i,late_tag j⟩))
  exact Or.inr (Or.inr (Or.inr ⟨late_tag i,late_tag j⟩))

theorem ordinary_two (h : (x,y) ∈ secondCredit s t) : two (code s t x) (code t s y) := by
  have e := (Finset.mem_sdiff.mp h).1
  simp only [twicePaid,Finset.mem_union,Finset.mem_product,tight] at e
  rcases e with ((((⟨i,j⟩|⟨i,j⟩)|⟨i,j⟩)|⟨i,j⟩)|⟨i,j⟩)
  · exact Or.inl ⟨full_tag i,full_tag j⟩
  · exact Or.inr (Or.inl ⟨long_tag i,first_tag j⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i.imp full_tag short_tag,long_tag j⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨long_full_tag i,short_tag j⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨short_tag i,long_full_tag j⟩)))

def points (s t : Finset ℤ) (x y : ℤ) : ℤ :=
  (if (x,y) ∈ firstCredit s t (openings s t) then 1 else 0) +
  (if (x,y) ∈ secondCredit s t then 1 else 0) +
  2*(if (x,y) ∈ deep s t then 1 else 0) + (if (x,y) ∈ shallow s t then 1 else 0)

theorem award_eq (s t : Finset ℤ) (x y : ℤ) :
    award s t (x,-1-y) = points s t x y := by
  simp only [award,token,common,show -1-(-1-y)=y by omega,points]

theorem ordinary (d : (x,y) ∉ deep s t) (a : (x,y) ∉ shallow s t) :
    points s t x y ≤ bonus (code s t x) (code t s y) := by
  obtain ⟨lo,g,h,_⟩ := table (code s t x) (code t s y)
  simp only [points,d,a,↓reduceIte]
  by_cases two : (x,y) ∈ secondCredit s t
  · have := h (ordinary_two two)
    omega
  simp only [two,↓reduceIte]
  by_cases one : (x,y) ∈ firstCredit s t (openings s t)
  · have := g (ordinary_one one)
    simp only [one,↓reduceIte]
    omega
  simp only [one,↓reduceIte]
  omega

def outside (s t : Finset ℤ) (x y : ℤ) : ℤ :=
  if x ∈ marks s t ∧ y ∈ marks t s ∧ x+y ≠ 0 ∧ x+y ≠ 2 then 2 else 0

theorem outside_full (h : (x,y) ∈ front s t) (n : (x,y) ∉ narrow s t) :
    outside s t x y = 2 := by
  obtain ⟨i,j⟩ := Finset.mem_product.mp h
  exact ite_eq_left ⟨(Finset.mem_filter.mp i).1,(Finset.mem_filter.mp j).1,
    fun e => n (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,e⟩)),
    fun e => n (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,e⟩))⟩

theorem opening (d : (x,y) ∉ deep s t) (a : (x,y) ∉ shallow s t)
    (op : Cuts.opens (heads s) (reflect (-1) (heads t)) (x,-1-y)) :
    points s t x y ≤ outside s t x y := by
  simp only [points,d,a,↓reduceIte]
  by_cases b : (x,y) ∈ secondCredit s t
  · obtain ⟨h,n⟩ := Finset.mem_sdiff.mp b
    rw [outside_full (twice_sub _ _ h) n]
    omega
  by_cases e : (x,y) ∈ firstCredit s t (openings s t)
  · have z : (x,y) ∈ openings s t := Finset.mem_filter.mpr ⟨first_sub _ _ _ e,op⟩
    rcases Finset.mem_union.mp e with h|h
    · obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp h
      rw [outside_full mem (fun g => no (Finset.mem_inter.mpr ⟨z,g⟩))]
      omega
    rcases Finset.mem_union.mp h with h|h
    · exact ((Finset.mem_sdiff.mp h).2 z).elim
    rcases Finset.mem_union.mp h with h|h
    · exact (a h).elim
    exact (d (Finset.image_mono deepPair Finset.sdiff_subset h)).elim
  simp only [outside,b,e,↓reduceIte]
  split <;> omega

end SquareFold.Units.Bonus
