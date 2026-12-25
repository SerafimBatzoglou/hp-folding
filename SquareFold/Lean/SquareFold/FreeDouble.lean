module

public import SquareFold.CapPrice

/-! An unmarked double is absent from both marked-unit products.
A long first mark on a double opposite it gives one more half
contact, except possibly at the outside opening. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Tag

def freeD (s t : Finset ℤ) := pairs s \ hits s t
def longD (s t : Finset ℤ) := (pairs s).filter fun x => x ∈ marks s t ∧ x-2 ∉ s

variable {s t : Finset ℤ} {x y : ℤ}

theorem freeHead (h : x ∈ freeD s t) : x ∈ heads s :=
  pair_head (Finset.mem_sdiff.mp h).1

theorem longHead (h : x ∈ longD s t) : x ∈ heads s :=
  pair_head (Finset.mem_filter.mp h).1

theorem longHit (h : x ∈ longD s t) : x ∈ hits s t :=
  Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).2.1,(Finset.mem_filter.mp (longHead h)).2⟩)

theorem longBoth_sub (s t : Finset ℤ) : longBoth s t ⊆ longD s t := by
  intro x h
  obtain ⟨b,g⟩ := Finset.mem_filter.mp h
  obtain ⟨f,p,_⟩ := Finset.mem_filter.mp b
  exact Finset.mem_filter.mpr ⟨p,(Finset.mem_filter.mp f).1,g⟩

theorem free_misses (h : x ∈ freeD s t) : x ∉ marks s t ∧ x+2 ∉ marks s t := by
  obtain ⟨p,no⟩ := Finset.mem_sdiff.mp h
  have a : x ∉ marks s t := fun m => no (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨m,(Finset.mem_filter.mp (pair_head p)).2⟩))
  refine ⟨a,fun m => no (Finset.mem_union_right _ ?_)⟩
  apply Finset.mem_image.mpr
  refine ⟨x+2,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,?_⟩,?_⟩,by omega⟩
  · rwa [show x+2-2=x by omega]
  rwa [show x+2-2=x by omega]

theorem free_code (h : x ∈ freeD s t) : code s t x = 1 ∨ code s t x = 2 := by
  obtain ⟨a,b⟩ := free_misses h
  simp only [Tag.code,(Finset.mem_sdiff.mp h).1,a,b,↓reduceIte]
  split <;> decide

theorem long_code (h : x ∈ longD s t) : code s t x = 4 ∨ code s t x = 8 := by
  obtain ⟨p,m,g⟩ := Finset.mem_filter.mp h
  simp only [Tag.code,p,m,g,↓reduceIte]
  split <;> decide

theorem free_separate (h : x ∈ freeD s t) (p : y ∈ pairs t) :
    x+y ≠ -2 ∧ x+y ≠ -4 := by
  have a := (Finset.mem_sdiff.mp h).1
  obtain ⟨u,v⟩ := free_misses h
  constructor
  · intro e
    exact u (Finset.mem_filter.mpr ⟨start a,by rw [show -x=y+2 by omega]; exact finish p⟩)
  intro e
  exact v (Finset.mem_filter.mpr ⟨finish a,by rw [show -(x+2)=y+2 by omega]; exact finish p⟩)

theorem free_award (p : x ∈ pairs s) (q : y ∈ pairs t)
    (h : x ∈ freeD s t ∨ y ∈ freeD t s) :
    points s t x y = 0 ∧ x+y ≠ -2 ∧ x+y ≠ -4 := by
  have sep : x+y ≠ -2 ∧ x+y ≠ -4 := by
    rcases h with a|b
    · exact free_separate a q
    have := free_separate b p
    omega
  have z : (x,y) ∉ hits s t ×ˢ hits t s := by
    intro e
    obtain ⟨a,b⟩ := Finset.mem_product.mp e
    exact h.elim (fun f => (Finset.mem_sdiff.mp f).2 a) (fun f => (Finset.mem_sdiff.mp f).2 b)
  have a : (x,y) ∉ firstCredit s t (openings s t) := fun e => z (first_sub _ _ _ e)
  have b : (x,y) ∉ secondCredit s t := fun e =>
    z (eligible s t (Finset.mem_union_left _ (twice_sub _ _ (Finset.mem_sdiff.mp e).1)))
  have c : (x,y) ∉ deep s t := fun e => sep.2 (deep_turn e).1
  have d : (x,y) ∉ shallow s t := fun e => sep.1 (shallow_turn e).1
  exact ⟨by simp [points,a,b,c,d],sep⟩

theorem free_bonus (h : (x ∈ longD s t ∧ y ∈ freeD t s) ∨
    (x ∈ freeD s t ∧ y ∈ longD t s))
    (g : ¬ Cuts.opens (heads s) (reflect (-1) (heads t)) (x,-1-y)) :
    points s t x y + 1 ≤ posted s t x y := by
  have p : x ∈ pairs s := h.elim (fun e => (Finset.mem_filter.mp e.1).1)
    (fun e => (Finset.mem_sdiff.mp e.1).1)
  have q : y ∈ pairs t := h.elim (fun e => (Finset.mem_sdiff.mp e.2).1)
    (fun e => (Finset.mem_filter.mp e.2).1)
  obtain ⟨a,b,c⟩ := free_award p q (h.elim (fun e => Or.inr e.2) (fun e => Or.inl e.1))
  simp only [a,posted,b,c,false_and,g,↓reduceIte]
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · rcases long_code l with e|e <;> rcases free_code r with f|f <;> rw [e,f] <;> decide
  rcases free_code l with e|e <;> rcases long_code r with f|f <;> rw [e,f] <;> decide

end SquareFold.Units.Bonus
