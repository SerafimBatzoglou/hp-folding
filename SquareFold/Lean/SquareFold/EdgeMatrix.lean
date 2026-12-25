module

public import SquareFold.Classes
public import SquareFold.Directional

/-! Construct the marked-edge matrix from two actual finite sets.
The counting lemmas do not require either set to be an interval. -/
@[expose] public section
namespace SquareFold.Units
open Middle

def joint (s t : Finset ℤ) := (seconds s t).filter fun x => -x-2 ∈ pairs t
def mixedPair (s t : Finset ℤ) := (seconds s t).filter fun x => -x ∈ pairs t

variable {s t : Finset ℤ} {x : ℤ}

theorem joint_rev (h : x ∈ joint s t) : -x ∈ joint t s := by
  obtain ⟨sec,o⟩ := Finset.mem_filter.mp h
  obtain ⟨mark,p⟩ := Finset.mem_filter.mp sec
  obtain ⟨mx,mt⟩ := Finset.mem_filter.mp mark
  simp only [joint,seconds,marks,Finset.mem_filter,show - -x=x by omega]
  exact ⟨⟨⟨mt,mx⟩,o⟩,p⟩

theorem joint_eq (s t : Finset ℤ) : (joint s t).card = (joint t s).card := by
  apply Finset.card_bij (fun x _ => -x) (fun _ => joint_rev)
  · intros; omega
  exact fun x h => ⟨-x,joint_rev h,by omega⟩

theorem mixed_rev (h : x ∈ mixedPair s t) : -x+2 ∈ mixedPair t s := by
  obtain ⟨sec,o⟩ := Finset.mem_filter.mp h
  have p := (Finset.mem_filter.mp sec).2
  simp only [mixedPair,seconds,marks,Finset.mem_filter,show -(-x+2)=x-2 by omega,
    show -x+2-2= -x by omega]
  exact ⟨⟨⟨finish o,start p⟩,o⟩,p⟩

theorem mixed_eq (s t : Finset ℤ) : (mixedPair s t).card = (mixedPair t s).card := by
  apply Finset.card_bij (fun x _ => -x+2) (fun _ => mixed_rev)
  · intros; omega
  exact fun x h => ⟨-x+2,mixed_rev h,by omega⟩

def leftOver (s t : Finset ℤ) :=
  (seconds s t).filter fun x => -x-2 ∉ pairs t ∧ -x ∉ pairs t

theorem leftOver_bound (s t : Finset ℤ) : (leftOver s t).card ≤ (long t s).card := by
  apply Finset.card_le_card_of_injOn (fun x => -x)
  · intro x h
    obtain ⟨sec,prev,no⟩ := Finset.mem_filter.mp h
    obtain ⟨site,neg⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp sec).1
    apply solo_sub
    simp only [solos,marks,Finset.mem_filter,show - -x=x by omega]
    exact ⟨⟨neg,site⟩,prev,no⟩
  intro x _ y _ h
  change -x= -y at h
  omega

theorem split_seconds (s t : Finset ℤ) :
    (joint s t).card+(mixedPair s t).card+(leftOver s t).card = (seconds s t).card := by
  have dis : Disjoint (joint s t) (mixedPair s t) := by
    rw [Finset.disjoint_left]
    intro x h g
    exact prior (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2
  have dis' : Disjoint (joint s t ∪ mixedPair s t) (leftOver s t) := by
    rw [Finset.disjoint_left]
    intro x h g
    obtain ⟨_,one,two⟩ := Finset.mem_filter.mp g
    rcases Finset.mem_union.mp h with h|h
    · exact one (Finset.mem_filter.mp h).2
    exact two (Finset.mem_filter.mp h).2
  have eq : (joint s t ∪ mixedPair s t) ∪ leftOver s t = seconds s t := by
    ext x
    simp only [joint,mixedPair,leftOver,Finset.mem_union,Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint dis,← Finset.card_union_of_disjoint dis',eq]

def matrix (s t : Finset ℤ) : Matrix (marks s t).card where
  f := (both s t).card
  g := (both t s).card
  c := (short s t).card
  d := (short t s).card
  i := (alone s t).card
  j := (alone t s).card
  A := (long s t).card
  B := (long t s).card
  z := (joint s t).card
  h := (mixedPair s t).card
  n := (longBoth s t).card
  m := (longBoth t s).card
  hf := by omega
  hg := by omega
  hc := by omega
  hd := by omega
  hi := by omega
  hj := by omega
  ha := by omega
  hb := by omega
  hz := by omega
  hn := by omega
  hm := by omega
  sizeX := by have := total s t; omega
  sizeY := by have := total t s; have := marks_symm s t; omega
  pairedX := by have := split_seconds s t; have := seconds_count s t; omega
  pairedY := by
    have := split_seconds t s
    have := seconds_count t s
    rw [joint_eq s t,mixed_eq s t]
    omega
  singleX := by
    have := split_seconds t s
    have := seconds_count t s
    have := leftOver_bound t s
    rw [joint_eq s t,mixed_eq s t]
    omega
  singleY := by
    have := split_seconds s t
    have := seconds_count s t
    have := leftOver_bound s t
    omega
  forceX := by have := forced t s; omega
  forceY := by have := forced s t; omega

theorem directed_bound (s t : Finset ℤ) :
    ((marks s t).card:ℤ)^2-3*(marks s t).card ≤ 2*(matrix s t).credit :=
  (matrix s t).half

end SquareFold.Units
