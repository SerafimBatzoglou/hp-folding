module

public import FccHP.Isolation

/-! Quantitative marker isolation for every binary word and unrestricted
fold. The additional seeds are computed from the word conditions. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N k R T : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t : ℤ} {S : Finset (Idx w)}

def Marker (l u : ℤ → ℤ) (z : ℤ) := u z = l z + 2

structure Strip (f : Fold w) (x d v p q : Site) (N k : ℕ) (l u : ℤ → ℤ) : Prop where
  slab : f.Slab x d v p q N l u
  good : f.RegularBox x N k
  length : 200 ≤ k
  wide : 21*k < N

def InRows (N : ℕ) (z : ℤ) := -(N : ℤ)+2 < z ∧ z < (N : ℤ)-2

namespace Strip
variable (a : f.Strip x d v p q N k l u)

include a in
theorem thickness (m : InRows N z) : u z = l z+1 ∨ Marker l u z := by
  unfold InRows at m
  have h := a.slab.gap (z := z) (by unfold Small; omega)
  unfold Marker
  by_contra! e
  have bad := a.slab.isolate (z := z) (t := z) (i := l z+1) (b := l z+2)
    a.good a.wide a.length m m (by omega)
    (by simp only [MiddleRow]; omega) (by simp only [MiddleRow]; omega)
  omega

include a in
theorem origin_marker : Marker l u 0 := by
  have L := a.length
  have W := a.wide
  rcases a.thickness (z := 0) (by unfold InRows; omega) with h|h
  · have s := a.slab.high0
    have t' := a.slab.low0
    omega
  · exact h

include a in
theorem spacing (mz : InRows N z) (mt : InRows N t) (hz : Marker l u z) (ht : Marker l u t)
    (ord : z < t) : (k : ℤ) < 200*(t-z) := by
  by_contra! no
  unfold Marker at hz ht
  have bad := a.slab.isolate (z := z) (t := t) (i := l z+1) (b := l t+1)
    a.good a.wide a.length mz mt (by omega)
    (by simp only [MiddleRow]; omega) (by simp only [MiddleRow]; omega)
  omega

theorem peaks (m : -(N : ℤ)+3 < z ∧ z < (N : ℤ)-3) (h : Marker l u z) :
    a.slab.top.Peak z ∧ a.slab.bottom.Peak z := by
  have m0 : InRows N z := by unfold InRows; omega
  have m1 : InRows N (z-1) := by unfold InRows; omega
  have m2 : InRows N (z+1) := by unfold InRows; omega
  have len := a.length
  have left := (a.thickness m1).resolve_right (fun g => by
    have := a.spacing m1 m0 g h (by omega)
    omega)
  have right := (a.thickness m2).resolve_right (fun g => by
    have := a.spacing m0 m2 h g (by omega)
    omega)
  have s := a.slab.low (z-1)
  have t' := a.slab.high (z-1)
  have r := a.slab.low z
  have v' := a.slab.high z
  rw [sub_add_cancel] at s t'
  change (u z = u (z-1) ∧ u (z+1) = u z-1) ∧
    (0-z-l z = 0-(z-1)-l (z-1) ∧ 0-(z+1)-l (z+1) = 0-z-l z-1)
  unfold Marker at h
  omega

end Strip

theorem stripZone_mono {A B : Finset Site} (m : A ⊆ B) :
    f.stripZone A R T ⊆ f.stripZone B R T := by
  intro y h
  rcases Finset.mem_union.mp h with l'|l'
  · obtain ⟨t,g,n⟩ := Finset.mem_biUnion.mp l'
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨t,Finset.union_subset_union (Finset.Subset.refl _) m g,n⟩)
  · exact Finset.mem_union_right _ l'

theorem center_strip {i : Idx w} (a : Center i) (lo : 15390 ≤ R)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R) (length : 200 ≤ k) (wide : 21*k < N)
    (seeds : rowSeeds w k ⊆ S) (out : f.pos i ∉ f.stripZone (S.image f.pos) R T) :
    ∃ d v p q l u, f.Region R T d (f.pos i) ∧ f.Strip (f.pos i) d v p q N k l u := by
  have m := Finset.image_subset_image (f := f.pos) ((prefix_subset_row w k).trans seeds)
  obtain ⟨d,v,p,q,l,u,b,g⟩ := center_slab (f := f) a lo le room (fun t => out (stripZone_mono m t))
  have clean := (stripZone_clean out).2
  refine ⟨d,v,p,q,l,u,b,g,?_,length,wide⟩
  intro j h
  exact regular_of_out (fun r => clean _ (box_mono h (by omega))
    (Finset.mem_image.mpr ⟨j,seeds r,rfl⟩))

/-- Every center outside the displayed loss and seed budget is a marker.
Elsewhere in its patch only the two possible thicknesses occur, and
different marker rows are separated by more than k/200. -/
theorem marker_patch (f : Fold w) (R T N k : ℕ) (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T)
    (room : 3*N+4 ≤ R) (length : 200 ≤ k) (wide : 21*k < N) :
    ∃ E : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (rowSeeds w k).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      ∀ i : Idx w, Center i → i ∉ E →
        ∃ d v p q l u, f.Strip (f.pos i) d v p q N k l u ∧ Marker l u 0 ∧
          (∀ z, InRows N z → u z = l z+1 ∨ Marker l u z) ∧
          ∀ z t, InRows N z → InRows N t → Marker l u z → Marker l u t →
            z < t → (k : ℤ) < 200*(t-z) := by
  refine ⟨f.discarded (rowSeeds w k) R T,f.discard_bound _ _ _,?_⟩
  intro i a m
  obtain ⟨d,v,p,q,l,u,_,r⟩ := center_strip (f := f) a lo le room length wide
    (Finset.Subset.refl _) (fun h => m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  exact ⟨d,v,p,q,l,u,r,r.origin_marker,fun _ h => r.thickness h,
    fun _ _ h g => r.spacing h g⟩

end FccHP.Fold
