module

public import HP3D.StripSection

/-! Every restored internal H of a paid section is an extra site. Its credits can be added to those of the retained set against the same padded bar. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {a : Gaps} {x y z : ℤ} {n k r : ℕ} {A B : Finset Site}

theorem enlarged (p : Lower.Placed a (bay x y z n) (pt x 0 z) (pt y 0 (z+n-1)) k
    (retained z n A ∪ B)) (d : Disjoint B (retained z n A)) :
    Extra z n B := by
  intro v e
  obtain ⟨u,w⟩ := Returns.Tube.witness p (mem_union_right _ e)
  obtain ⟨_,_,c,l,h⟩ := u.1
  refine ⟨cell v,w,l,h,c,?_⟩
  by_contra! g
  have i : site (cell v) ∈ spine z n := spine_mem.mpr ⟨by omega,by omega,by omega,l,h⟩
  exact disjoint_left.mp d e (mem_union_left _ (w ▸ i))

theorem enlarge (p : Extra z n A) (d : Disjoint B (retained z n A)) :
    mass z n A + volume B + 2*links B (donors z n A) = mass z n (A∪B) := by
  have h : Disjoint A B := (d.mono_right subset_union_right).symm
  unfold mass donors
  rw [links_comm B,links_union (p.off _ _),volume_union h,links_union h,
    links_comm (pad z n) B]
  omega

theorem Section.settle (p : Section a 0 0 z n A k r) :
    ∃ C, Face a z n k C ∧ r ≤ mass z n C := by
  obtain ⟨u,c,B,q,d,_,_,g⟩ := p.pay
  have t := enlarged q d
  refine ⟨A∪B,⟨p.pos,?_,?_⟩,?_⟩
  · intro v e
    rcases mem_union.mp e with e|e
    · exact p.extra v e
    exact t v e
  · rw [retained,← union_assoc]
    exact q.mono (fun _ h => h.1) le_rfl (Subset.refl _)
  rw [← enlarge p.extra d]
  omega

end

end HP3D.Profile.Runs.Strip
