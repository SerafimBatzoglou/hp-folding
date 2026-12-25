module

public import CubicHP.Travel

/-! Orient one leaf with the physical path. The orientation is selected
    from the walk and need not be the word direction at this stage. -/
@[expose] public section
namespace CubicHP
open Spell Fold

structure Seat {w : Word} (f : Fold w) (j x : Idx w) (rev : Bool) (t : Site) : Prop where
  side : Across (-axisAt f j) t
  atMiddle : f.pos x = f.pos j + t
  dir : facing f x rev = -axisAt f j

namespace Seat
variable {w : Word} {f : Fold w} {j x y : Idx w} {rev rev' : Bool} {t v : Site}

theorem port_eq (h : Seat f j x rev t) : port f x rev = inTip f j+t := by
  rw [port,h.atMiddle,h.dir,inTip,add_right_comm]

theorem adj (h : Seat f j x rev t) : Adj (f.pos x) (f.pos j) := by
  rw [h.atMiddle]
  exact adj_symm (adj_add h.side.unit _)

theorem distinct (h : Seat f j x rev t) (k : Seat f j y rev' v) :
    x ≠ y ↔ t ≠ v := by
  rw [← f.unique.ne_iff,h.atMiddle,k.atMiddle]
  simp

end Seat
namespace Row.Frame
variable {g m n B : ℕ} {ss : List Strand} {ds : List ℕ} {gs : List Gate}
  {z : Row B gs ds} {f : Fold (word g m ss)} {i j k x : Idx (word g m ss)}
  {t : Site}

theorem sideMiddle (p : z.Frame f n i j k) (role : Roles B ss)
    (tr : Across (-axisAt f j) t) :
    ∃ b ∈ neighbors f j, f.pos b = f.pos j+t := by
  obtain ⟨q,a⟩ := p.next
  obtain ⟨tri,black⟩ := a.start.leaf _ tr
  obtain ⟨b,_,eb⟩ := tri.2.1
  have c : Clear f 5 (inTip f j) := p.clear.move a.start.face.1.unit
  have leaf := (face_leaf role tri (c.ready.clean.move tr.unit) eb).mpr black
  have eq : f.pos b = f.pos j+t := by
    rw [eb,add_right_comm (f.pos j) (-axisAt f j),add_neg_cancel_right]
  exact ⟨b,Finset.mem_filter.mpr ⟨leaf,by rw [eq]; exact adj_symm (adj_add tr.unit _)⟩,eq⟩

theorem side_of_neighbor (p : z.Frame f n i j k) (role : Roles B ss)
    (mem : x ∈ neighbors f j) : ∃ t, Across (-axisAt f j) t ∧ f.pos x = f.pos j+t := by
  obtain ⟨q,a⟩ := p.next
  have eq : (sides (-axisAt f j)).image (f.pos j + ·) = (neighbors f j).image f.pos := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr (p.sideMiddle role (mem_sides.mp hv))
    · rw [Finset.card_image_of_injective _ (add_right_injective _),sides_card a.start.face.1.unit]
      exact Finset.card_image_le.trans (p.four role).le
  have m := Finset.mem_image_of_mem f.pos mem
  rw [← eq] at m
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp m
  exact ⟨v,mem_sides.mp hv,e.symm⟩

theorem seat (p : z.Frame f n i j k) (role : Roles B ss) (mem : x ∈ neighbors f j) :
    ∃ rev t, Seat f j x rev t := by
  obtain ⟨q,a⟩ := p.next
  obtain ⟨t,tr,eq⟩ := p.side_of_neighbor role mem
  have c : f.Ready 53 (f.pos x) := p.clear.ready.near (adj_box (adj_symm (Finset.mem_filter.mp mem).2))
  obtain ⟨_,_,_,occ,_⟩ := leaf_occurs (Finset.mem_filter.mp mem).1
  have tip := (occ.tips c).1.1
  have face := (a.start.leaf _ tr).1.1
  rw [add_right_comm (f.pos j) (-axisAt f j),← eq] at face
  by_cases h : axisAt f x = -axisAt f j
  · exact ⟨false,t,tr,eq,h⟩
  · have e := opposite_faces (syntax_word ..) c.clean.weaken face tip h
    exact ⟨true,t,tr,eq,by rw [facing,e]; simp⟩

end Row.Frame
end CubicHP
