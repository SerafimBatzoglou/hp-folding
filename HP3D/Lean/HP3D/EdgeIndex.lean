module

public import HP3D.Diagonal

/-! Index each same-face edge in the direction of the next row.
Opposite-face edges use each orientation separately. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Way
namespace Fund
abbrev Links := Finset (Ix × Ix)

def arrows (E : Finset Ix) (f : Ix → Ix) : Links :=
  E.image fun i => (i,f i)
def forward (E : Finset Ix) := arrows E nextZ ∪ arrows E diag
def across (E : Finset Ix) :=
  arrows E (peer flat) ∪ arrows E (peer tilt) ∪ arrows E (peer high)
def inside (s : Slide) := s.grid.filter s.deep
def chosen (E : Finset Ix) := (forward E ∪ (forward E).image Prod.swap) ∪ across E

variable {s : Slide} {i j : Ix}

theorem arrows_disjoint (E : Finset Ix) {f g : Ix → Ix} (v : ∀ i ∈ E, f i ≠ g i) :
    Disjoint (arrows E f) (arrows E g) := by
  apply disjoint_left.mpr
  intro e u h
  obtain ⟨i,l,rfl⟩ := mem_image.mp u
  obtain ⟨j,_,p⟩ := mem_image.mp h
  obtain ⟨rfl,b⟩ := Prod.mk.inj p
  exact v _ l b.symm

theorem face_sep (s : Slide) {u v : Way} (e : u ≠ v) :
    Disjoint (arrows (inside s) (peer u)) (arrows (inside s) (peer v)) :=
  arrows_disjoint _ fun _ l f => e (peer_unique (mem_filter.mp l).2 f)

theorem level_sep (s : Slide) :
    Disjoint (arrows (inside s) nextZ) (arrows (inside s) diag) := by
  apply arrows_disjoint
  intro i b v
  have e := diag_eq (deep_ok (mem_filter.mp b).2)
  rw [← v] at e
  have p : (i.2:ℤ)-side (color (target i.1)) = i.2 := congrFun (site_injective e) 0
  have := side_ne (face (target i.1))
  omega

theorem forward_info (e : (i,j) ∈ forward (inside s)) :
    color j.1 = color i.1 ∧ level j.1 = level i.1-side (color i.1) := by
  rcases mem_union.mp e with b|b <;> obtain ⟨x,h,v⟩ := mem_image.mp b <;>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj v <;>
    obtain ⟨_,d,c,_⟩ := s.target_ok (active_ok (deep_ok (mem_filter.mp h).2)) <;> exact ⟨c,d⟩

theorem no_repeats (s : Slide) :
    Disjoint (forward (inside s)) ((forward (inside s)).image Prod.swap) := by
  apply disjoint_left.mpr
  intro e u h
  obtain ⟨⟨x,y⟩,l,rfl⟩ := mem_image.mp h
  obtain ⟨c,v⟩ := forward_info l
  obtain ⟨_,z⟩ := forward_info (show (y,x) ∈ _ from u)
  rw [c,v] at z
  have := side_ne (face x.1)
  omega

theorem across_info (e : (i,j) ∈ across (inside s)) : color j.1 ≠ color i.1 := by
  have a (w : Way) (u : (i,j) ∈ arrows (inside s) (peer w)) : color j.1 ≠ color i.1 := by
    obtain ⟨x,h,v⟩ := mem_image.mp u
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
    rw [(peer_info (mem_filter.mp h).2 w).1]; omega
  exact (mem_union.mp e).elim (fun f => (mem_union.mp f).elim (a flat) (a tilt)) (a high)

theorem disjoint (s : Slide) :
    Disjoint (forward (inside s) ∪ (forward (inside s)).image Prod.swap) (across (inside s)) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ h e
  apply across_info e
  rcases mem_union.mp h with b|b
  · exact (forward_info b).1
  obtain ⟨⟨u,v⟩,l,z⟩ := mem_image.mp b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
  exact (forward_info l).1.symm

end Fund
end
end HP3D.Lower.Patch
