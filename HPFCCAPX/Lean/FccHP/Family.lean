module

public import FccHP.Band

/-! Families of complete pieces launched at consecutive P tips. Each
letter contributes to the occupied volume exactly once. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {k M N : ℕ} {I : Finset ℤ}
  {S : Finset (Piece w k M)} {z j L U l u : ℤ}

namespace Piece

theorem ends_injective (f : Fold w) (k M : ℕ) :
    Function.Injective (fun b : Piece w k M => f.pos b.finish) := by
  intro a b e
  have h : a.finish = b.finish := f.unique e
  exact a.unique a.finish_mem (by rw [h]; exact b.finish_mem)

theorem volume (f : Fold w) (S : Finset (Piece w k M)) :
    (S.biUnion fun b => b.letters.image f.pos).card = ∑ b ∈ S, b.len := by
  have disj : (S : Set (Piece w k M)).PairwiseDisjoint (fun b => b.letters.image f.pos) := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro a _ b _ ⟨y,h⟩
    obtain ⟨l',r'⟩ := Finset.mem_inter.mp h
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp l'
    obtain ⟨j',n,e⟩ := Finset.mem_image.mp r'
    exact a.unique m (by rw [← f.unique e]; exact n)
  rw [Finset.card_biUnion disj]
  exact Finset.sum_congr rfl (fun b _ => by rw [Finset.card_image_of_injective _ f.unique,b.size])

end Piece
namespace Fold.Panel
variable (a : f.Panel N)

def Emitted (b : Piece w k M) (z L U : ℤ) :=
  ∃ j, L ≤ j ∧ j ≤ U ∧ f.pos b.start = a.outer z j

theorem family (emit : ∀ j, L ≤ j → j ≤ U → ∃ b : Piece w k M, f.pos b.start = a.outer z j) :
    ∃ S : Finset (Piece w k M), S.card = (Finset.Icc L U).card ∧ ∀ b ∈ S, a.Emitted b z L U := by
  classical
  let I := Finset.Icc L U
  have pick (j : I) := emit j.val (Finset.mem_Icc.mp j.property).1 (Finset.mem_Icc.mp j.property).2
  let B := fun j => Classical.choose (pick j)
  have eq (j : I) : f.pos (B j).start = a.outer z j.val := Classical.choose_spec (pick j)
  have inj : Function.Injective B := by
    intro r s h
    have e : a.outer z r.val = a.outer z s.val := by rw [← eq,← eq,h]
    exact Subtype.ext (a.unique (j := r.val) (z := z) (.inr rfl) (.inr e)).2
  refine ⟨I.attach.image B,by rw [Finset.card_image_of_injective _ inj,Finset.card_attach],?_⟩
  intro b hb
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨j.val,(Finset.mem_Icc.mp j.property).1,(Finset.mem_Icc.mp j.property).2,eq _⟩

theorem capacity_bound (ord : L ≤ U) (mz : Margin N M z)
    (pad : -(N : ℤ)+M ≤ L ∧ U ≤ (N : ℤ)-M)
    (starts : ∀ b ∈ S, a.Emitted b z L U)
    (conf : ∀ b ∈ S, a.Confined l u b.len (f.prefixPath b.start)) :
    ∑ b ∈ S, b.len ≤ 2*(Finset.Icc l u).card*((Finset.Icc L U).card+M) := by
  rw [← Piece.volume f S]
  apply le_trans _ (a.band_card ord l u z M)
  apply Finset.card_le_card
  intro y h
  obtain ⟨b,m,g⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j,lo,hi,e⟩ := starts _ m
  exact a.in_band mz (by unfold Margin; omega) ⟨lo,hi⟩ e (conf _ m) g

end Fold.Panel
end FccHP
