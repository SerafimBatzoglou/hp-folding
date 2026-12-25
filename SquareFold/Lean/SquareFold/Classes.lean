module

public import SquareFold.Mate

/-! The four classes of marked units, with coordinates on the first
arm. Reflection gives the same definitions on the other arm. -/
@[expose] public section
namespace SquareFold.Units
variable {s t : Finset ℤ} {x : ℤ}

def firsts (s t : Finset ℤ) := (marks s t).filter (fun x => x-2 ∉ pairs s)
def both (s t : Finset ℤ) := (firsts s t).filter (fun x => x ∈ pairs s ∧ x+2 ∈ marks s t)
def firstOnly (s t : Finset ℤ) := (firsts s t).filter (fun x => ¬(x ∈ pairs s ∧ x+2 ∈ marks s t))
def short (s t : Finset ℤ) := (firstOnly s t).filter (fun x => x-2 ∈ s)
def long (s t : Finset ℤ) := (firstOnly s t).filter (fun x => x-2 ∉ s)
def longBoth (s t : Finset ℤ) := (both s t).filter (fun x => x-2 ∉ s)
def alone (s t : Finset ℤ) := (seconds s t).filter (fun x => x-2 ∉ marks s t)

theorem marks_symm (s t : Finset ℤ) : (marks s t).card = (marks t s).card := by
  apply Finset.card_bij (fun x _ => -x)
  · simp only [marks,Finset.mem_filter]
    rintro x ⟨hx,h⟩
    exact ⟨h,by rw [show - -x=x by omega]; exact hx⟩
  · intros; omega
  intro x hx
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
  refine ⟨-x,Finset.mem_filter.mpr ⟨b,?_⟩,by omega⟩
  rw [show - -x=x by omega]
  exact a

theorem seconds_count (s t : Finset ℤ) :
    (seconds s t).card = (both s t).card + (alone s t).card := by
  have eq : (both s t).card = ((seconds s t).filter fun x => x-2 ∈ marks s t).card := by
    apply Finset.card_bij (fun x _ => x+2)
    · intro x hx
      obtain ⟨fst,pair,m⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_filter,show x+2-2=x by omega]
      exact ⟨Finset.mem_filter.mpr ⟨m,by rw [show x+2-2=x by omega]; exact pair⟩,
        (Finset.mem_filter.mp fst).1⟩
    · intros; omega
    intro y hy
    obtain ⟨sec,m⟩ := Finset.mem_filter.mp hy
    obtain ⟨hit,pair⟩ := Finset.mem_filter.mp sec
    refine ⟨y-2,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,?_⟩,pair,?_⟩,by omega⟩
    · exact fun prev => prior prev pair
    rw [show y-2+2=y by omega]
    exact hit
  rw [eq]
  exact (Finset.card_filter_add_card_filter_not _).symm

theorem total (s t : Finset ℤ) :
    2*(both s t).card+(short s t).card+(alone s t).card+(long s t).card =
      (marks s t).card := by
  have marks' : (seconds s t).card+(firsts s t).card = (marks s t).card :=
    Finset.card_filter_add_card_filter_not _
  have first : (both s t).card+(firstOnly s t).card = (firsts s t).card :=
    Finset.card_filter_add_card_filter_not _
  have only : (short s t).card+(long s t).card = (firstOnly s t).card :=
    Finset.card_filter_add_card_filter_not _
  have := seconds_count s t
  omega

theorem solo_sub : solos s t ⊆ long s t := by
  intro x h
  obtain ⟨m,prev,no⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨m,prev⟩,fun pair => no pair.1⟩,solo_long h⟩

theorem forced (s t : Finset ℤ) :
    (short s t).card ≤ (long t s).card + (longBoth t s).card := by
  have f : (short s t).card ≤ (long t s ∪ longBoth t s).card := by
    apply Finset.card_le_card_of_injOn (fun x => -x)
    · intro x hx
      obtain ⟨one,prev⟩ := Finset.mem_filter.mp hx
      obtain ⟨first,no⟩ := Finset.mem_filter.mp one
      obtain ⟨m,notSec⟩ := Finset.mem_filter.mp first
      obtain ⟨site,other⟩ := Finset.mem_filter.mp m
      have p : x ∈ pairs s := by
        by_contra h
        apply notSec
        rw [criterion,show x-2+2=x by omega]
        exact ⟨prev,site,h⟩
      have absent : -x-2 ∉ t := by
        intro hit
        apply no
        exact ⟨p,Finset.mem_filter.mpr ⟨finish p,by rw [show -(x+2)= -x-2 by omega]; exact hit⟩⟩
      have fst : -x ∈ firsts t s := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨other,by rw [show - -x=x by omega]; exact site⟩,
         fun h => absent (start h)⟩
      apply Finset.mem_union.mpr
      by_cases h : -x ∈ pairs t ∧ -x+2 ∈ marks t s
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨fst,h⟩,absent⟩)
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨fst,h⟩,absent⟩)
    intro x _ y _ h
    change -x= -y at h
    omega
  exact f.trans (Finset.card_union_le _ _)

end SquareFold.Units
