module

public import FccHP.VisitJoins

/-! Sufficient conditions for exclusion from the word-side piece
seeds. These checks also cover unmarked P spacers of any length. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

structure Checked (k M : ℕ) (i : Idx w) : Prop where
  prefix_ok : Center i → Prefix 512 i
  regular : Regular k i
  attached : Attached i
  complete : Complete k M i

theorem Checked.clean (h : Checked k M i) : i ∉ pieceSeeds w k M := by
  simp only [pieceSeeds,faceSeeds,rowSeeds,prefixSeeds,Finset.mem_union,Finset.mem_filter]
  rintro (((⟨_,c,fail⟩|⟨_,fail⟩)|⟨_,fail⟩)|⟨_,fail⟩)
  · exact fail (h.prefix_ok c)
  · exact fail h.regular
  · exact fail h.attached
  · exact fail h.complete

theorem Checked.spacer (p : i ∉ hs w) (empty : alt i = ∅) : Checked k M i := by
  have no : ¬ Center i := fun h => p h.1
  exact ⟨fun h => (no h).elim,⟨fun h => (no h).elim,fun h => by
    simp [Tip,empty] at h⟩,fun h => (p h).elim,fun h => by simp [empty] at h⟩

namespace Piece
variable (b : Piece w k M)
include b

theorem contains (h : (b.start.val ≤ i.val ∧ i.val ≤ b.finish.val) ∨
    (b.finish.val ≤ i.val ∧ i.val ≤ b.start.val)) : i ∈ b.letters := by
  have len := b.two
  unfold Piece.len at len
  have e : 2*b.half-1 < 2*b.half := by omega
  change (b.start.val ≤ i.val ∧ i.val ≤ (arm b.start (2*b.half-1)).val) ∨
    ((arm b.start (2*b.half-1)).val ≤ i.val ∧ i.val ≤ b.start.val) at h
  by_cases dir : toRight b.start
  · have := b.run.right dir e
    have lt : i.val-b.start.val < 2*b.half := by omega
    exact b.mem.mpr ⟨_,lt,Fin.ext (by rw [atIdx,b.run.right dir lt]; omega)⟩
  · have := b.run.left dir e
    have lt : b.start.val-i.val < 2*b.half := by omega
    exact b.mem.mpr ⟨_,lt,Fin.ext (by have := b.run.left dir lt; unfold atIdx; omega)⟩

theorem marked (h : i ∈ b.letters) : (alt i).Nonempty := by
  obtain ⟨r,lt,rfl⟩ := b.mem.mp h
  have := b.two
  by_cases first : r = 0
  · subst r
    exact ⟨_,b.run.chain 0 (by omega : 0+1 < b.len)⟩
  · have prev := alt_symm (b.run.chain (r-1) (by omega : r-1+1 < b.len))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at prev
    exact ⟨_,prev⟩

theorem no_center (h : i ∈ b.letters) : ¬Center i := by
  intro c
  exact (b.marked h).ne_empty c.2

theorem checked (h : i ∈ b.letters) (mid : Center j) (edge : Along b.finish j)
    (last : LongTip k b.finish) : Checked k M i := by
  have no := b.no_center h
  refine ⟨fun c => (no c).elim,⟨fun c => (no c).elim,?_⟩,?_,fun _ => ⟨b,h⟩⟩
  · intro tip
    by_cases black : i ∈ hs w
    · rw [b.black_tip h tip black]; exact last
    · rw [b.white_tip h tip black]; exact b.run.shorten b.long
  · intro black tip
    rw [b.black_tip h tip black]
    exact ⟨_,mid,edge⟩

end Piece
end FccHP
