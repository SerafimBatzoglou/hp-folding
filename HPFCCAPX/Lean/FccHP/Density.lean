module

public import FccHP.Finish

/-! Density of markers from the upper length bound on complete pieces.
The H end may lie at the starting site itself. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N k M R T : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t : ℤ}
open Panel

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

include a in
theorem density (mz : Margin N (M+4) z) :
    ∃ t, z-M ≤ t ∧ t ≤ z+M ∧ Marker l u t := by
  have m : Small N z := by unfold Margin at mz; unfold Small; omega
  have n : Small N 0 := by unfold Small; omega
  have g := (a.slab.top.clean_base m n).here
  obtain ⟨_,mark,_⟩ := g.covers (a.slab.top.mixed m n)
  obtain ⟨b,r,hr,eq⟩ := a.through_mark (box_mono (a.slab.top.base_near m n) (by omega)) mark
  obtain ⟨t,s,e,atEnd⟩ := a.slab.top.to_finish (z := z) (j := 0)
    (by unfold Margin at *; omega) (by unfold Margin at *; omega) hr (.inl eq)
  have len : b.len ≤ M := b.bound
  unfold Within at e
  unfold Margin at mz
  have gap := a.slab.gap (z := t) (by unfold Small; omega)
  rw [Slab.top_base] at atEnd
  obtain ⟨y,_,h1,h2,h3,_⟩ := a.finish_center (by unfold Deep; omega) (by omega) (by omega) atEnd
  exact ⟨y,by omega,by omega,h3⟩

include a in
theorem nearby_next (m : Margin N (2*M+5) z) (h : Marker l u z) :
    ∃ t, Successive l u z t ∧ t-z ≤ 2*(M : ℤ)+1 := by
  obtain ⟨r,r1,r2,g⟩ := a.density (z := z+M+1) (by unfold Margin at *; omega)
  let A := (Finset.Ioc z r).filter (Marker l u)
  have ne : A.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega),g⟩⟩
  obtain ⟨i,h'⟩ := Finset.mem_filter.mp (Finset.min'_mem A ne)
  rw [Finset.mem_Ioc] at i
  refine ⟨A.min' ne,⟨h,h',i.1,?_⟩,by omega⟩
  intro y lo hi bad
  have s : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega),bad⟩
  exact (not_lt_of_ge (Finset.min'_le A y s)) hi

include a in
theorem nearby_prev (m : Margin N (2*M+5) z) (h : Marker l u z) :
    ∃ t, Successive l u t z ∧ z-t ≤ 2*(M : ℤ)+1 := by
  obtain ⟨r,r1,r2,g⟩ := a.density (z := z-M-1) (by unfold Margin at *; omega)
  let A := (Finset.Ico r z).filter (Marker l u)
  have ne : A.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),g⟩⟩
  obtain ⟨i,h'⟩ := Finset.mem_filter.mp (Finset.max'_mem A ne)
  rw [Finset.mem_Ico] at i
  refine ⟨A.max' ne,⟨h',h,i.2,?_⟩,by omega⟩
  intro y lo hi bad
  have s : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),bad⟩
  exact (not_lt_of_ge (Finset.le_max' A y s)) lo

end Bounded
end FccHP.Fold

namespace FccHP.Fold
variable {w : Word}

/-- Both widths at an arbitrary surviving center are defined and small. -/
theorem bounded_patch (f : Fold w) (R T N k M : ℕ)
    (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    (length : 400 ≤ k) (wide : 21*k < N) (enough : 2*M+5 ≤ N) :
    ∃ E : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (pieceSeeds w k M).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      ∀ i : Idx w, Center i → i ∉ E →
        ∃ d v p q l u z t, f.Bounded (f.pos i) d v p q N k M l u ∧
          Successive l u z 0 ∧ Successive l u 0 t ∧
          -z ≤ 2*(M : ℤ)+1 ∧ t ≤ 2*(M : ℤ)+1 := by
  refine ⟨f.discarded (pieceSeeds w k M) R T,f.discard_bound _ _ _,?_⟩
  intro i a h
  obtain ⟨d,v,p,q,l,u,b⟩ := center_bounded a lo le room length wide (Finset.Subset.refl _) h
  have m : Panel.Margin N (2*M+5) 0 := by unfold Panel.Margin; omega
  obtain ⟨z,l1,l2⟩ := b.nearby_prev m b.toStrip.origin_marker
  obtain ⟨t,r1,r2⟩ := b.nearby_next m b.toStrip.origin_marker
  exact ⟨d,v,p,q,l,u,z,t,b,l1,r1,by omega,by omega⟩

end FccHP.Fold
