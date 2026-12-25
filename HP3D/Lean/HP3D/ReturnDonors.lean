module

public import HP3D.ReturnPlaced

/-! All geometric payments for the two selected H residues. Donor columns may be shared by different joins. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

def donor (x z : ℤ) := site (pt x 2 z)

def donors (f triple : Bool) : Finset Site :=
  {donor 0 (sign f),donor 1 (sign f)} ∪
    (if f then {donor 0 2,donor 1 2} else ∅) ∪
    (if triple then {donor 2 (sign f)} else ∅)

theorem donor_count (f triple : Bool) :
    links (selectedSites f) (donors f triple) =
    3 + 2*f.toNat + triple.toNat := by
  cases f <;> cases triple <;> decide +kernel

theorem internal (f : Bool) : volume (selectedSites f) = 2 := by
  cases f <;> decide +kernel

theorem different (f triple : Bool) : Disjoint (selectedSites f) (donors f triple) := by
  cases f <;> cases triple <;> decide +kernel

theorem donor_total (f triple : Bool) (B : Finset Site) (h : donors f triple ⊆ B)
    (u : Disjoint (selectedSites f) B) :
    volume B + 2*(4+2*f.toNat+triple.toNat) ≤ volume (selectedSites f ∪ B) := by
  have d := links_mono (Finset.Subset.refl (selectedSites f)) h
  rw [donor_count] at d
  rw [volume_union u,internal]
  omega

def Allowed (p q lo hi : ℤ) : Set Cell := {v |
    (v 0 = 0 ∨ v 0 = 1) ∧ -lo ≤ v 2 ∧ v 2 ≤ hi ∧
    (v 2 = 0 → (v 0 = 0 → p ≤ v 1) ∧ (v 0 = 1 → q ≤ v 1)) ∧
    (v 2 ≠ 0 → 3 ≤ v 1)}

theorem allowed (p q : ℤ) (f : Bool) :
    room p q f ⊆ Allowed p q (if f then 0 else 2) (if f then 2 else 0) := by
  intro v h
  simp only [room,flank,middle,further,roof,top,Set.mem_union,Set.mem_insert_iff,
    Set.mem_ofPred] at h
  simp only [Allowed,Set.mem_ofPred]
  rcases h with ((h|h)|(h|h|h|h))|(h|h)
  all_goals try subst v
  all_goals cases f <;> simp [head,sign] at * <;> omega

end Face

end HP3D.Profile.Runs.Returns
