module

public import FccHP.Piece

/-! Enlarge the explicit set of exceptional indices by marked letters
outside complete alternating intervals with unlike ends. -/
@[expose] public section
namespace FccHP
variable {w : Word} {i : Idx w} {N k M R T : ℕ}

def Complete (k M : ℕ) (i : Idx w) :=
  (alt i).Nonempty → ∃ b : Piece w k M, i ∈ b.letters

open scoped Classical in
noncomputable def pieceSeeds (w : Word) (k M : ℕ) :=
  faceSeeds w k ∪ Finset.univ.filter (fun i : Idx w => ¬ Complete k M i)

theorem face_subset_piece (w : Word) (k M : ℕ) : faceSeeds w k ⊆ pieceSeeds w k M :=
  Finset.subset_union_left

open scoped Classical in
theorem complete_of_out (e : i ∉ pieceSeeds w k M) : Complete k M i :=
  Classical.byContradiction (fun n => e (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)))

theorem Complete.at_tip (e : Complete k M i) (h : Tip i) : ∃ b : Piece w k M, i ∈ b.letters :=
  e (Finset.card_pos.mp (by rw [show (alt i).card = 1 from h]; decide))

namespace Fold
variable {f : Fold w} {x d v p q : Site} {l u : ℤ → ℤ} {S : Finset (Idx w)}

structure Bounded (f : Fold w) (x d v p q : Site) (N k M : ℕ) (l u : ℤ → ℤ) : Prop
    extends f.Rising x d v p q N k l u where
  full : ∀ j, f.pos j ∈ box (3*N+4) x → Complete k M j

theorem center_bounded (a : Center i) (lo : 15390 ≤ R)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R) (length : 400 ≤ k) (wide : 21*k < N)
    (seeds : pieceSeeds w k M ⊆ S) (out : i ∉ f.discarded S R T) :
    ∃ d v p q l u, f.Bounded (f.pos i) d v p q N k M l u := by
  obtain ⟨d,v,p,q,l,u,b⟩ := center_rising a lo le room length wide
    ((face_subset_piece w k M).trans seeds) out
  have miss : f.pos i ∉ f.stripZone (S.image f.pos) R T :=
    fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have clean := (stripZone_clean miss).2
  refine ⟨d,v,p,q,l,u,b,?_⟩
  intro j h
  exact complete_of_out (fun r => clean _ (box_mono h (by omega))
    (Finset.mem_image.mpr ⟨j,seeds r,rfl⟩))

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u) {y : Site}

include a in
theorem at_white (near : y ∈ box (3*N+4) x) (color : y ∉ f.black)
    {s : Site} (tip : f.marks y = {s}) : ∃ b : Piece w k M, f.pos b.start = y := by
  obtain ⟨j,eq,h⟩ := single_tip tip
  obtain ⟨b,g⟩ := (a.full j (by rw [eq]; exact near)).at_tip h
  have n : j ∉ hs w := by rw [← f.black_pos,eq]; exact color
  exact ⟨b,by rw [← b.white_tip g h n]; exact eq⟩

include a in
theorem through_mark (near : y ∈ box (3*N+4) x) {s : Site} (mark : s ∈ f.marks y) :
    ∃ b : Piece w k M, ∃ r < b.len, f.prefixPath b.start r = y := by
  obtain ⟨i,e,j,m,_⟩ := f.mem_marks.mp mark
  obtain ⟨b,g⟩ := a.full i (by rw [e]; exact near) ⟨j,m⟩
  obtain ⟨r,h,rfl⟩ := b.mem.mp g
  exact ⟨b,r,h,e⟩

end Bounded
end Fold
end FccHP
