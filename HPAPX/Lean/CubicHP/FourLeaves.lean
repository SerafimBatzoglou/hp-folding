module

public import CubicHP.Exclusive

/-! Count the middle H indices of the four transverse leaves, then
    remove both visits of the central supply. -/
@[expose] public section
namespace CubicHP
open Spell
variable {g m n B : ℕ} {ss : List Strand} {ds : List ℕ} {gs : List Gate}
  {z : Row B gs ds} {f : Fold (word g m ss)} {i j k x : Idx (word g m ss)}

theorem Row.Frame.four (p : z.Frame f n i j k) (role : Roles B ss) :
    (neighbors f j).card = 4 := by
  obtain ⟨q,a⟩ := p.next
  let u := -axisAt f j
  have sub : (sides u).image (f.pos j + ·) ⊆ (neighbors f j).image f.pos := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    have tr := mem_sides.mp ht
    obtain ⟨tri,black⟩ := a.start.leaf _ tr
    obtain ⟨b,_,eb⟩ := tri.2.1
    have c : Clear f 5 (f.pos j+u) := p.clear.move a.start.face.1.unit
    have leaf := (face_leaf role tri (c.ready.clean.move tr.unit) eb).mpr black
    have eq : f.pos b = f.pos j+t := by
      change f.pos b = f.pos j+u+t+ -u at eb
      rw [eb,add_right_comm (f.pos j) u,add_neg_cancel_right]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
      ⟨leaf,by rw [eq]; exact adj_symm (adj_add tr.unit _)⟩,eq⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (add_right_injective _),
    sides_card (show u ∈ dirs from a.start.face.1.unit)] at le
  exact le.antisymm' (four_neighbors f p.firstSide.hub)

def vacant (f : Fold (word g m ss)) (i j k : Idx (word g m ss)) :=
  ((neighbors f j).erase i).erase k

theorem mem_vacant : x ∈ vacant f i j k ↔
    x ≠ k ∧ x ≠ i ∧ x ∈ leaves g m ss ∧ Adj (f.pos x) (f.pos j) := by
  simp only [vacant,Finset.mem_erase,neighbors,Finset.mem_filter]

theorem Row.Frame.two (p : z.Frame f n i j k) (role : Roles B ss) :
    (vacant f i j k).card = 2 := by
  have hi : i ∈ neighbors f j :=
    Finset.mem_filter.mpr ⟨p.firstSide.leaf,adj_symm p.firstSide.adj⟩
  have hk : k ∈ (neighbors f j).erase i := Finset.mem_erase.mpr ⟨p.distinct.symm,
    Finset.mem_filter.mpr ⟨p.thirdSide.leaf,adj_symm p.thirdSide.adj⟩⟩
  rw [vacant,Finset.card_erase_of_mem hk,Finset.card_erase_of_mem hi,p.four role]

end CubicHP
