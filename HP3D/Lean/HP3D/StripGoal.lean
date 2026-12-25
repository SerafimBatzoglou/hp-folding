module

public import HP3D.StripNine

/-! One conditional endpoint, with eleven concrete binary bills and the two compact circulation tests. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library
open Train

def selected : Finset ℕ := indices ∪ Affine.ids ∪ {33,34}

theorem full_set : insert 32 selected = Compact.offers := by decide +kernel

theorem assembled (s : Coverage .steep) (p : Coverage .plain)
    (w : ∀ i ∈ Affine.ids, Affine.Paid i) : Compact.Layouts selected ∧ Compact.Extra := by
  obtain ⟨a,b⟩ := comparison s p
  refine ⟨?_,b⟩
  intro L i h
  simp only [selected,mem_union] at h
  rcases h with (h|h)|h
  · exact a L i h
  · exact Affine.layouts w L i h
  exact Compact.present L i h

theorem sufficient (s : Coverage .steep) (p : Coverage .plain)
    (w : ∀ i ∈ Affine.ids, Affine.Paid i) (r : Compact.Regional selected)
    (c : Compact.Comparison Compact.offers) : ThreeQuarters := by
  obtain ⟨a,b⟩ := assembled s p w
  exact Compact.without32 (by decide +kernel) a b r (full_set.symm ▸ c)

def Verified (F : Flags → ℤ) :=
  ∃ M Z C B P, Balanced M Z C P ∧ 11 ≤ M ∧ Initial B P F

theorem via_prefixes (s : Verified (bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ Affine.ids, Affine.Paid i) (r : Compact.Regional selected)
    (c : Compact.Comparison Compact.offers) : ThreeQuarters := by
  obtain ⟨_,_,_,_,_,u,d,h⟩ := s
  obtain ⟨_,_,_,_,_,v,e,k⟩ := p
  exact sufficient (u.steep d h) (v.plain e k) w r c

end Detour.Library

end HP3D.Profile.Runs.Strip
