module

public import SquareFold.GroupSites

/-! For an edge from y to x = y+1, put the two arm coordinates at
x and −1−y. They are opposites. Increasing coordinates on each arm
therefore implement the two opposite readings. -/
@[expose] public section
namespace SquareFold.Units

variable {s t : Finset ℤ} {x y : ℤ}

theorem start (h : x ∈ pairs s) : x ∈ s := ((criterion _ _).mp h).1
theorem finish (h : x ∈ pairs s) : x+2 ∈ s := ((criterion _ _).mp h).2.1
theorem apart (h : x ∈ pairs s) : x+2 ∉ pairs s := ((criterion _ _).mp h).2.2
theorem prior (h : x-2 ∈ pairs s) : x ∉ pairs s := by
  simpa only [show x-2+2=x by omega] using apart h

def marks (s t : Finset ℤ) := s.filter (fun x => -x ∈ t)

def seconds (s t : Finset ℤ) := (marks s t).filter (fun x => x-2 ∈ pairs s)

def solos (s t : Finset ℤ) :=
  (marks s t).filter (fun x => x-2 ∉ pairs s ∧ x ∉ pairs s)

theorem solo_long (h : x ∈ solos s t) : x-2 ∉ s := by
  obtain ⟨mark,prev,next⟩ := Finset.mem_filter.mp h
  have p := (Finset.mem_filter.mp mark).1
  intro hp
  apply prev
  rw [criterion,show x-2+2=x by omega]
  exact ⟨hp,p,next⟩

def mate (t : Finset ℤ) (x : ℤ) := if -x ∈ pairs t then -x+2 else -x

theorem mate_in (h : x ∈ seconds s t) : mate t x ∈ seconds t s ∪ solos t s := by
  obtain ⟨mark,pair⟩ := Finset.mem_filter.mp h
  obtain ⟨xm,neg⟩ := Finset.mem_filter.mp mark
  rw [Finset.mem_union,mate]
  split
  · rename_i paired
    left
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨finish paired,by rw [show -(-x+2)=x-2 by omega]; exact start pair⟩,
      by rw [show -x+2-2= -x by omega]; exact paired⟩
  rename_i notPair
  have keep : -x ∈ marks t s := Finset.mem_filter.mpr ⟨neg,by rw [show - -x=x by omega]; exact xm⟩
  by_cases p : -x-2 ∈ pairs t
  · exact Or.inl (Finset.mem_filter.mpr ⟨keep,p⟩)
  exact Or.inr (Finset.mem_filter.mpr ⟨keep,p,notPair⟩)

theorem mate_injective : Set.InjOn (mate t) (seconds s t : Set ℤ) := by
  intro x hx y hy eq
  have px := (Finset.mem_filter.mp hx).2
  have py := (Finset.mem_filter.mp hy).2
  have nx := prior px
  have ny := prior py
  have one : y-2 ≠ x := fun e => nx (e ▸ py)
  have two : x-2 ≠ y := fun e => ny (e ▸ px)
  unfold mate at eq
  split_ifs at eq <;> omega

theorem mixed (s t : Finset ℤ) :
    (seconds s t).card ≤ (seconds t s).card + (solos t s).card := by
  exact le_trans (Finset.card_le_card_of_injOn (mate t) (fun _ => mate_in) mate_injective)
    (Finset.card_union_le _ _)

end SquareFold.Units
