module
public import TriAPX.ContactPair

/-! An explicit circuit from two overlapping contacts, with its exact
length and its full interval of enclosed residues when pages differ. -/
@[expose] public section
namespace TriAPX.ContactPair
open Finset
variable {w : Word} {f : Fold w} (B : ContactPair f)

theorem adjacent (i : ℕ) (hi : i < B.length) :
    Adj (f.pos (B.index i)) (f.pos (B.index (i+1))) := by
  by_cases last : i+1 = B.length
  · rw [last,B.close_index,show i = B.length-1 by omega,B.second_end]
    exact (((f.mem_contacts (i := B.a.1) (j := B.a.2)).mp B.ha).2.2.1).symm
  rcases lt_trichotomy i B.first with l|e|r
  · apply f.step
    rw [B.forward_index l.le,B.forward_index l]
    omega
  · rw [e,B.first_end,B.next_start]
    exact ((f.mem_contacts (i := B.b.1) (j := B.b.2)).mp B.hb).2.2.1
  have p := B.other_index r hi
  have q := B.other_index (i := i+1) (by omega) (by omega)
  by_cases dir : B.b.2.val ≤ B.a.2.val
  · rw [ite_eq_left dir] at p q
    exact f.step _ _ (by omega)
  rw [ite_eq_right dir] at p q
  unfold length second at hi last
  exact (f.step _ _ (by omega)).symm

def circuit : Circuit where
  p i := f.pos (B.index i)
  len := B.length
  pos := by unfold length; omega
  loop := by rw [B.close_index,B.start_index]
  step := B.adjacent
  simple _ hi _ hj eq := B.index_inj hi hj (f.avoid eq)

def pieces := Icc B.a.1 B.b.1 ∪ Icc (min B.a.2 B.b.2) (max B.a.2 B.b.2)

theorem member {i : ℕ} (hi : i < B.length) : B.index i ∈ B.pieces := by
  have := B.start
  simp only [pieces,mem_union,mem_Icc,min_le_iff,le_max_iff,Fin.le_def]
  rcases le_or_gt i B.first with le|gt
  · rw [B.forward_index le]
    unfold first at le
    omega
  rw [B.other_index gt hi]
  unfold length second at hi
  split <;> omega

theorem hit {j : Idx w} (hj : j ∈ B.pieces) : ∃ i < B.length, B.index i = j := by
  simp only [pieces,mem_union,mem_Icc,min_le_iff,le_max_iff,Fin.le_def] at hj
  rcases hj with h|h
  · have u : j.val-B.a.1.val ≤ B.first := by unfold first; omega
    refine ⟨j.val-B.a.1.val,by unfold length; omega,?_⟩
    rw [Fin.ext_iff,B.forward_index u]
    omega
  let k := if B.b.2.val ≤ B.a.2.val then j.val-B.b.2.val else B.b.2.val-j.val
  have hi : B.first+1+k < B.length := by
    unfold k length second
    split <;> omega
  refine ⟨B.first+1+k,hi,?_⟩
  rw [Fin.ext_iff,B.other_index (by omega) hi]
  unfold k
  split <;> omega

theorem rim_eq : B.circuit.rim = B.pieces.image f.pos := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem f.pos (B.member (mem_range.mp hi))
  intro hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  obtain ⟨i,hi,rfl⟩ := B.hit hj
  exact mem_image_of_mem B.circuit.p (mem_range.mpr hi)

def middle := Ioo B.b.1 (min B.a.2 B.b.2)

theorem open_part (pg : f.page B.a ≠ f.page B.b) :
    B.middle.image f.pos ⊆ B.circuit.disk \ B.circuit.rim := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  simp only [middle,mem_Ioo,lt_min_iff,Fin.lt_def] at hj
  rw [mem_sdiff,B.circuit.mem_disk,B.rim_eq]
  refine ⟨f.opposite_encloses B.ha B.hb B.start B.overlap B.distinct pg hj.1
    (lt_min hj.2.1 hj.2.2),?_⟩
  intro bad
  obtain ⟨i,hi,eq⟩ := mem_image.mp bad
  obtain rfl := f.avoid eq
  simp only [pieces,mem_union,mem_Icc,min_le_iff,le_max_iff,Fin.le_def] at hi
  omega

theorem mass (pg : f.page B.a ≠ f.page B.b) :
    B.middle.card ≤ (B.circuit.disk \ B.circuit.rim).card := by
  have t := card_le_card (B.open_part pg)
  rwa [card_image_of_injective _ f.avoid] at t

end TriAPX.ContactPair
