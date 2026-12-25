module

public import HP3D.ReturnAssembly

/-! Pasting adds the payments. Only the sets of paid internal residues need separation. Donor sets can overlap arbitrarily. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Layout
open Grid Lower FccHP

variable {a b : Gaps} {s t : Set Cell} {x y z : Cell} {k l u v : ℕ}
  {A B C D E F : Finset Site}

theorem footprint (p : Lower.Placed a s x y k A) : x ∈ s ∧ y ∈ s := by
  obtain ⟨_,f,_⟩ := p
  exact ⟨f.start ▸ f.inside _ (Nat.zero_le _),f.finish ▸ f.inside _ le_rfl⟩

theorem payable (p : Lower.Placed a s x y k (A ∪ C)) (r : site y ∉ C)
    (e : ∀ d ∈ s, d ∈ t → d=y) {w : Site} (h : w ∈ C) : cell w ∉ t := by
  intro i
  obtain ⟨g,f⟩ := Tube.witness p (mem_union_right _ h)
  exact r ((congrArg site (e _ g i)).symm.trans f ▸ h)

theorem Built.append (p : Built a s x y k A D u) (q : Built b t y z l B E v)
    (e : ∀ d ∈ s, d ∈ t → d=y) :
    Built (a++b) (s∪t) x z (k+l) (A∪B) (D∪E) (u+v) := by
  obtain ⟨C,f,g,h,i,r⟩ := p
  obtain ⟨F,j,m,n,o,w⟩ := q
  have outside {d : Site} (l : d ∈ F) : cell d ∉ s :=
    payable j.reverse n (fun _ b a => e _ a b) l
  have dis : Disjoint C F := disjoint_left.mpr fun _ l k =>
    outside k (Tube.witness f (mem_union_right _ l)).1
  refine ⟨C∪F,?_,?_,?_,?_,?_⟩
  · apply (f.append j e).mono (Set.Subset.refl _) le_rfl
    intro j
    simp only [mem_union]
    tauto
  · apply disjoint_left.mpr
    intro d t' s'
    rcases mem_union.mp t' with l|l <;> rcases mem_union.mp s' with a|a
    · exact disjoint_left.mp g l a
    · exact payable f i e l (Tube.witness j (mem_union_left _ a)).1
    · exact outside l (Tube.witness f (mem_union_left _ a)).1
    exact disjoint_left.mp m l a
  · intro a
    have t := outside (Or.resolve_left (mem_union.mp a) h)
    rw [cell_site] at t
    exact t (footprint f).1
  · intro a
    have t := payable f i e (Or.resolve_right (mem_union.mp a) o)
    rw [cell_site] at t
    exact t (footprint j).2
  rw [volume_union dis,links_union dis]
  have := links_mono (Finset.Subset.refl C) (show D ⊆ D∪E from subset_union_left)
  have := links_mono (Finset.Subset.refl F) (show E ⊆ D∪E from subset_union_right)
  omega

theorem Built.join (p : Built a s x y k A D u) (q : Built b t y z l B D v)
    (e : ∀ d ∈ s, d ∈ t → d=y) :
    Built (a++b) (s∪t) x z (k+l) (A∪B) D (u+v) := by
  simpa only [Finset.union_idempotent] using p.append q e

end Layout

end HP3D.Profile.Runs.Returns
