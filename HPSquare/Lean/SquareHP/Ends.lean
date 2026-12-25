module

public import SquareHP.Middle

/-! At either end of an ordered run, use its degree-two B vertex and
    distinguish the contact into the run from the remaining contact. -/
@[expose] public section
namespace SquareHP

theorem Fold.other {w : Word} (f : Fold w) {i j : HPos w} (di : f.Full i)
    (_edge : f.graph.Adj i j) : ∃ k, f.graph.Adj i k ∧ k ≠ j := by
  have h : 1 < (f.mates i.val).card := by rw [show (f.mates i.val).card = 2 from di]; decide
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
  by_cases e : x = j.val
  · exact ⟨⟨y,(f.mem_mates.mp hy).1⟩,hy,fun a => ne (e.trans (congrArg Subtype.val a).symm)⟩
  · exact ⟨⟨x,(f.mem_mates.mp hx).1⟩,hx,fun a => e (congrArg Subtype.val a)⟩

namespace Rails.Size.Program

variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {c d : f.graph.ConnectedComponent}

namespace Spine
variable (C : B.Spine f c) (e : Bool)

def slot (e : Bool) (t : ℕ) := if e then 18-t else t
def atEnd (t : ℕ) := C.v (slot e t)

theorem run : Segment f B.arm c (C.atEnd e) := by
  cases e
  · exact C.seg
  · exact C.seg.reverse

theorem fixed (D : B.Spine f d) (t : ℕ) (ht : t ≤ 18) :
    B.arm (C.atEnd e t) = B.arm (D.atEnd e t) :=
  C.same_arm D _ (by unfold slot; split <;> omega)

theorem fixed_page (D : B.Spine f d) :
    f.page (C.atEnd e 0).val (C.atEnd e 1).val =
    f.page (D.atEnd e 0).val (D.atEnd e 1).val := by
  have a := (C.run e).step 0 (by decide)
  have b := (D.run e).step 0 (by decide)
  have h := B.arms.contact f (D.atEnd e 0).property
    (show (D.atEnd e 1).val ∈ f.mates (D.atEnd e 0).val from b)
  have x := C.fixed e D 0 (by decide)
  have y := C.fixed e D 1 (by decide)
  unfold arm at x y
  rw [← x,← y] at h
  exact B.arms.common_page f B.tailed (B.across f _ _ a)
    (B.arms.contact f (C.atEnd e 0).property a) h

theorem extra_exists :
    ∃ x, f.graph.Adj (C.atEnd e 0) x ∧ x ≠ C.atEnd e 1 :=
  f.other ((C.run e).full 0 (by decide)) ((C.run e).step 0 (by decide))

noncomputable def extra := (C.extra_exists e).choose

theorem edge : f.graph.Adj (C.atEnd e 0) (C.extra e) := (C.extra_exists e).choose_spec.1
theorem extra_ne : C.extra e ≠ C.atEnd e 1 := (C.extra_exists e).choose_spec.2

theorem extra_comp : f.graph.connectedComponentMk (C.extra e) = c :=
  (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (C.edge e).symm).trans
    ((C.run e).comp 0 (by decide))

theorem extra_A : (B.arm (C.extra e)).val < 11 :=
  (B.opposite_adj f _ _ (C.edge e).symm).mpr (C.run e).starts

theorem inner_A : (B.arm (C.atEnd e 1)).val < 11 :=
  (B.opposite_adj f _ _ ((C.run e).step 0 (by decide)).symm).mpr (C.run e).starts

def Bent : Prop :=
  f.page (C.atEnd e 0).val (C.extra e).val =
    f.page (C.atEnd e 0).val (C.atEnd e 1).val

theorem extra_diff (straight : ¬ C.Bent e) : B.arm (C.extra e) ≠ B.arm (C.atEnd e 1) := by
  intro eq
  have h := B.arms.contact f (C.atEnd e 0).property
    (show (C.extra e).val ∈ f.mates (C.atEnd e 0).val from C.edge e)
  unfold arm at eq
  rw [eq] at h
  have a := (C.run e).step 0 (by decide)
  exact straight (B.arms.common_page f B.tailed (B.across f _ _ a) h
    (B.arms.contact f (C.atEnd e 0).property a))

end Spine
end Rails.Size.Program
end SquareHP
