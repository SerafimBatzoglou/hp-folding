module

public import SquareFold.RegularPair

/-! Compare to the terminal rules, including the cap deduction
at inward distance one. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Tag

variable {s t : Finset ℤ} {x y : ℤ}

theorem deep_turn (h : (x,y) ∈ deep s t) :
    x+y = -4 ∧ x ∈ pairs s ∧ y ∈ pairs t := by
  obtain ⟨z,hz,e⟩ := Finset.mem_image.mp h
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
  simp only [deepPair,Prod.mk.injEq] at e
  exact ⟨by omega,e.1 ▸ (Finset.mem_filter.mp a).2,e.2 ▸ b⟩

theorem shallow_turn (h : (x,y) ∈ shallow s t) :
    x+y = -2 ∧ (x ∈ pairs s ∨ y ∈ pairs t) := by
  refine ⟨distance _ _ h,?_⟩
  have paired {s t : Finset ℤ} {x : ℤ} (e : x ∈ late s t) : x ∈ pairs s := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp e
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  rcases Finset.mem_union.mp h with h|h
  · exact Or.inl (paired (Finset.mem_product.mp (side_sub _ _ h)).1)
  obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
  have m := paired (Finset.mem_product.mp (side_sub _ _ hp)).1
  exact Or.inr (show (x,y).2 ∈ pairs t from e ▸ (show p.swap.2 ∈ pairs t from m))

theorem no_deep (d : (x,y) ∉ deep s t) : points s t x y ≤ 2 := by
  simp only [points,d,↓reduceIte]
  by_cases h : (x,y) ∈ shallow s t
  · have no : (x,y) ∉ secondCredit s t := fun g =>
      Finset.disjoint_left.mp (front_rest s t) (twice_sub _ _ (Finset.mem_sdiff.mp g).1)
        (shallow_sub _ _ h)
    simp only [no,↓reduceIte]
    omega
  simp only [h,↓reduceIte]
  omega

theorem near_mark (e : x+y = -2) (hx : x ∈ heads s) (p : y ∈ pairs t) :
    x ∈ marks s t := Finset.mem_filter.mpr ⟨head_mem hx,by
      rw [show -x = y+2 by omega]; exact finish p⟩

theorem near_full (e : x+y = -2) (hx : x ∈ heads s) (p : x ∈ pairs s) (q : y ∈ pairs t) :
    full (code s t x) := by
  apply full_tag
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨near_mark e hx q,(Finset.mem_filter.mp hx).2⟩,p,
    Finset.mem_filter.mpr ⟨finish p,by rw [show -(x+2)=y by omega]; exact start q⟩⟩

theorem terminal_one (hx : x ∈ heads s) (hy : y ∈ heads t)
    (e : x+y = -2) (p : x ∈ pairs s ∨ y ∈ pairs t) :
    terminal (code s t x) (code t s y) = 4 := by
  have r : y+x = -2 := by omega
  by_cases a : x ∈ pairs s
  · by_cases b : y ∈ pairs t
    · exact (table _ _).2.2.2.2 ⟨near_full e hx a b,near_full r hy b a⟩
    have eq : code t s y = 3 := by simp only [Tag.code,b,near_mark r hy a,↓reduceIte]
    simp [terminal,eq]
  have eq : code s t x = 3 := by simp only [Tag.code,a,near_mark e hx (p.resolve_left a),↓reduceIte]
  simp [terminal,eq]

theorem deep_full (e : x+y = -4) (p : x ∈ pairs s) (q : y ∈ pairs t)
    (h : x ∈ firsts s t) : full (code s t x) := by
  apply full_tag
  exact Finset.mem_filter.mpr ⟨h,p,Finset.mem_filter.mpr
    ⟨finish p,by rw [show -(x+2)=y+2 by omega]; exact finish q⟩⟩

theorem terminal_three (e : x+y = -4) (p : x ∈ pairs s) (q : y ∈ pairs t) :
    points s t x y ≤ terminal (code s t x) (code t s y) := by
  have no : (x,y) ∉ shallow s t := fun h => by have := (shallow_turn h).1; omega
  simp only [points,no,↓reduceIte]
  obtain ⟨lo,hi⟩ := (table (code s t x) (code t s y)).2.2.2
  by_cases b : (x,y) ∈ secondCredit s t
  · obtain ⟨i,j⟩ := Finset.mem_product.mp (twice_sub _ _ (Finset.mem_sdiff.mp b).1)
    have := hi ⟨deep_full e p q i,deep_full (by omega) q p j⟩
    omega
  simp only [b,↓reduceIte]
  omega

/-- Additional price in the marked comparison before inserting
blocks. In the overlap cases the base price has already been paid
by the backbone edges. -/
def posted (s t : Finset ℤ) (x y : ℤ) : ℤ :=
  let i := code s t x
  let j := code t s y
  if x+y = -2 ∧ (x ∈ pairs s ∨ y ∈ pairs t) then terminal i j - 2
  else if x+y = -4 ∧ x ∈ pairs s ∧ y ∈ pairs t then terminal i j
  else if Cuts.opens (heads s) (reflect (-1) (heads t)) (x,-1-y)
    then outside s t x y else bonus i j

theorem posted_bound (hx : x ∈ heads s) (hy : y ∈ heads t) :
    points s t x y ≤ posted s t x y := by
  unfold posted
  dsimp only
  split
  · rename_i h
    rw [terminal_one hx hy h.1 h.2]
    exact no_deep (fun e => by have := (deep_turn e).1; omega)
  rename_i h
  split
  · rename_i e
    exact terminal_three e.1 e.2.1 e.2.2
  rename_i e
  have a : (x,y) ∉ shallow s t := fun p => h (shallow_turn p)
  have d : (x,y) ∉ deep s t := fun p => e (deep_turn p)
  split
  · exact opening d a ‹_›
  exact ordinary d a

end SquareFold.Units.Bonus
