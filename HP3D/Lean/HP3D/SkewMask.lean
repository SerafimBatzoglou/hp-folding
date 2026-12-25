module

public import HP3D.SkewFoot

/-! Allocate each base and outer site from the footprint to the occupied or missing set according to the bit mask. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def mask (l : List Bool) (z X : ℤ) : Finset Site :=
  ((range l.length).filter fun i => l[i]?=some true).image fun i : ℕ => site (foot z (X+i) 1)

def used (l : List Bool) (z X : ℤ) : Finset Site :=
  (range l.length).image (fun i : ℕ => site (foot z (X+i) 0)) ∪ mask (l.map (!·)) z X

variable {l : List Bool} {z X : ℤ} {u : Site}

theorem mem_mask : u ∈ mask l z X ↔
    ∃ i : ℕ, i < l.length ∧ l[i]?=some true ∧ site (foot z (X+i) 1)=u := by
  simp only [mask,mem_image,mem_filter,mem_range,and_assoc]

theorem mem_used : u ∈ used l z X ↔
    ∃ i : ℕ, i < l.length ∧ (site (foot z (X+i) 0)=u ∨
      l[i]?=some false ∧ site (foot z (X+i) 1)=u) := by
  simp only [used,mem_union,mem_mask,List.length_map,mem_image,mem_range,List.getElem?_map]
  have h (a : Option Bool) : a.map (!·) = some true ↔ a=some false := by
    rcases a with _|(_|_) <;> decide
  simp_rw [h]
  grind

theorem disjoint : Disjoint (mask l z X) (used l z X) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨i,_,h,rfl⟩ := mem_mask.mp a
  obtain ⟨j,_,p|⟨k,p⟩⟩ := mem_used.mp b
  · have := (inject p).2; omega
  have e : j=i := by have := (inject p).1; omega
  rw [e,h] at k
  contradiction

theorem mask_nil (z X : ℤ) : mask [] z X=∅ := by ext; simp [mem_mask]

theorem mask_cons (a : Bool) (l : List Bool) (z X : ℤ) :
    mask (a::l) z X =
      (if a then {site (foot z X 1)} else ∅) ∪ mask l z (X+1) := by
  ext x
  rw [mem_union,mem_mask,mem_mask,List.length_cons]
  have e : x ∈ (if a then ({site (foot z X 1)} : Finset Site) else ∅) ↔
      a=true ∧ site (foot z X 1)=x := by cases a <;> simp [eq_comm]
  rw [e]
  constructor
  · rintro ⟨_|i,h,y,b⟩
    · left; simpa using And.intro y b
    right
    exact ⟨i,by omega,y,by rwa [show X+1+i=X+((i+1:ℕ):ℤ) by omega]⟩
  rintro (⟨rfl,rfl⟩|⟨i,h,y,b⟩)
  · exact ⟨0,by omega,rfl,by simp⟩
  exact ⟨i+1,by omega,y,by rwa [show X+((i+1:ℕ):ℤ)=X+1+i by omega]⟩

end HP3D.Profile.Runs.Skew
