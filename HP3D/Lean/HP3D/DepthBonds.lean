module

public import HP3D.DepthRails

/-! Recover all HH bonds of a connector with a positive final gap, even if it starts with arbitrarily many H residues. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Returns.LocalPath

def Ends (w : Gaps) := ∃ u a, w=u++[a] ∧ 0 < a

variable {w : Gaps} {v : Track} {s : Set Cell} {x y : Cell}

theorem Ends.long (p : Ends w) : 2 ≤ Lower.span w := by
  obtain ⟨u,a,rfl,h⟩ := p
  rw [span_append]
  simp [Lower.span,body]
  omega

theorem Ends.slot (p : Ends w) {i : ℕ} (g : i ∈ Returns.LocalPath.slots w) : i+1 < Lower.span w := by
  obtain ⟨u,a,rfl,h⟩ := p
  induction u generalizing i with
  | nil => simp [Returns.LocalPath.slots,h.ne'] at g
  | cons c u ih =>
    rw [List.cons_append,Returns.LocalPath.slots] at g
    rw [List.cons_append,show c::(u++[a])=[c]++(u++[a]) by rfl,span_append,
      show Lower.span [c]=c+1 by simp [Lower.span,body]]
    rcases mem_union.mp g with q|q
    · have : i=0 := by split at q <;> simp_all only [mem_singleton,notMem_empty]
      have := Ends.long (w:=u++[a]) ⟨u,a,rfl,h⟩
      omega
    obtain ⟨j,f,rfl⟩ := mem_image.mp q
    have := ih f
    omega

noncomputable def inner (w : Gaps) (v : Track) :=
  (((range (Lower.span w)).filter (fun i => 0 < i ∧ (core w)[i]? = some .H)).image
    fun i => site (v i))

theorem whole (t : Trace s x y (Lower.span w) v) {i : ℕ}
    (g : i < Lower.span w) (a : (core w)[i]? = some .H) :
    site (v i) ∈ inner w v ∪ {site x} := by
  rcases Nat.eq_zero_or_pos i with rfl|p
  · exact mem_union_right _ (mem_singleton.mpr (congrArg site t.start))
  exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr g,p,a⟩,rfl⟩)

theorem bonds (a : Ends w) (t : Trace s x y (Lower.span w) v)
    (p : Simple v (Lower.span w)) :
    2*(w.length - positives w) ≤ volume (inner w v ∪ {site x}) := by
  have eq {i j : ℕ} (l : i ≤ Lower.span w) (r : j ≤ Lower.span w)
      (f : site (v i) = site (v j)) := p i l j r (site_injective f)
  have d : Directed ((Returns.LocalPath.slots w).image (edge v)) (inner w v ∪ {site x}) := by
    apply directed_image (f:=fun i => site (v i)) (g:=fun i => site (v (i+1)))
    · intro i h
      obtain ⟨c,l,r⟩ := at_slot h
      exact ⟨whole t c l,whole t (a.slot h) r,t.step i c⟩
    intro i h j g e u
    have := eq (at_slot h).1.le (at_slot g).1 e
    have := eq (at_slot h).1 (at_slot g).1.le u
    omega
  have z := d.volume_le
  rw [card_image_of_injOn] at z
  · have := slots_count w; omega
  intro i h j g e
  exact eq (at_slot h).1.le (at_slot g).1.le (congrArg Prod.fst e)

end HP3D.Profile.Runs.Depth
