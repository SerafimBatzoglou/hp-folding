module

public import HP3D.StripJoin

/-! Count the two directions of each restored bond without using the edge between the retained endpoints. This allows detours with no polar bead at either end. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Returns.LocalPath

variable {s : Set Cell} {w : Gaps} {x y : Cell} {v : Track} {k : ℕ}

theorem charge {A D : Finset Site} {I : Finset Bond} (h : Directed I (A∪D))
    (g : Disjoint A D) (r : ∀ e ∈ I, e.1 ∉ D ∨ e.2 ∉ D) :
    2*I.card ≤ volume A + 2*links A D := by
  have d : Disjoint I (I.image Prod.swap) := by
    apply disjoint_left.mpr
    intro e i j
    obtain ⟨b,k,rfl⟩ := mem_image.mp j
    exact h.once _ k i
  have c : Disjoint (I ∪ I.image Prod.swap) (bonds D D) := by
    apply disjoint_left.mpr
    intro e u t
    rcases mem_union.mp u with i|i
    · obtain ⟨a,b⟩ := e
      obtain ⟨l,m,_⟩ := bond_mem.mp t
      exact (r _ i).elim (fun f => f l) (fun f => f m)
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp i
    obtain ⟨l,m,_⟩ := bond_mem.mp t
    exact (r _ ab).elim (fun f => f m) (fun f => f l)
  have m : (I ∪ I.image Prod.swap) ∪ bonds D D ⊆ bonds (A∪D) (A∪D) := by
    intro e t
    rcases mem_union.mp t with i|i
    · rcases mem_union.mp i with j|j
      · exact h.edges j
      obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp j
      obtain ⟨l,p,q⟩ := bond_mem.mp (h.edges ab)
      exact bond_mem.mpr ⟨p,l,adj_symm q⟩
    obtain ⟨a,b⟩ := e
    obtain ⟨l,p,q⟩ := bond_mem.mp i
    exact bond_mem.mpr ⟨mem_union_right _ l,mem_union_right _ p,q⟩
  have q := card_le_card m
  rw [card_union_of_disjoint c,card_union_of_disjoint d,card_image_of_injective _
    Prod.swap_injective,bonds_card,bonds_card] at q
  change _ + volume D ≤ volume (A∪D) at q
  rw [volume_union g] at q
  omega

theorem omitted (p : Simple v (Lower.span w)) (t : Trace s x y (Lower.span w) v)
    (e : 2 ≤ Lower.span w) :
    2*(w.length-positives w) ≤ volume (Depth.inner w v) +
      2*links (Depth.inner w v) {site x,site y} ∧
    Disjoint (Depth.inner w v) {site x,site y} := by
  let D := ({site x,site y} : Finset Site)
  have eq {i j : ℕ} (l : i ≤ Lower.span w) (r : j ≤ Lower.span w)
      (f : site (v i) = site (v j)) := p i l j r (site_injective f)
  have ends {i : ℕ} (a : i ≤ Lower.span w) (b : site (v i) ∈ D) :
      i=0 ∨ i=Lower.span w := by
    rcases mem_insert.mp b with l|l
    · exact .inl (eq a (Nat.zero_le _) (l.trans (congrArg site t.start.symm)))
    exact .inr (eq a le_rfl ((mem_singleton.mp l).trans (congrArg site t.finish.symm)))
  have d : Disjoint (Depth.inner w v) D := by
    apply disjoint_left.mpr
    intro a h g
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    obtain ⟨b,c,_⟩ := mem_filter.mp u
    rw [mem_range] at b
    have := ends b.le g
    omega
  let I := (Returns.LocalPath.slots w).image (edge v)
  have j {i : ℕ} (h : i ≤ Lower.span w) (a : (core w)[i]? = some .H) :
      site (v i) ∈ Depth.inner w v ∪ D := by
    rcases h.eq_or_lt with rfl|g
    · simp [D,t.finish]
    exact union_subset_union (Subset.refl _) (singleton_subset_iff.mpr
      (show site x ∈ D by simp [D])) (Depth.whole t g a)
  have h : Directed I (Depth.inner w v ∪ D) := by
    apply directed_image (f:=fun i => site (v i)) (g:=fun i => site (v (i+1)))
    · intro i a
      obtain ⟨b,l,r⟩ := at_slot a
      exact ⟨j b.le l,j b r,t.step i b⟩
    intro i h j g f u
    have := eq (at_slot h).1.le (at_slot g).1 f
    have := eq (at_slot h).1 (at_slot g).1.le u
    omega
  have r := charge h d (by
    intro b u
    obtain ⟨i,l,rfl⟩ := mem_image.mp u
    have a := (at_slot l).1
    by_contra! y
    have := ends a.le y.1
    have := ends a y.2
    omega)
  refine ⟨?_,d⟩
  unfold I D at r
  rw [card_image_of_injOn] at r
  · have := slots_count w; omega
  intro i a j b f
  exact eq (at_slot a).1.le (at_slot b).1.le (congrArg Prod.fst f)

end HP3D.Profile.Runs.Strip
