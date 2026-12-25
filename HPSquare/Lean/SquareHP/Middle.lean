module

public import SquareHP.Spine

/-! An arm separating a two-contact run can be detected by its potential.
    In particular the B arms on either side determine the middle arm. -/
@[expose] public section
namespace SquareHP

namespace Arms
variable {w : Word} {n : ℕ} (A : Arms w n) (f : Fold w)
    {i j k : HPos w} {r : Fin n}

theorem mark_page (i j : Idx w) :
    f.mark i j = (if f.page i j then 1 else 0) := by simp [Fold.mark,Fold.page]

theorem potential_step (tail : Tailed w) (a : f.graph.Adj i j) (r : Fin n) :
    A.potential f r (A.label j.val) = A.potential f r (A.label i.val) +
    (point (A.label i.val) r (f.mark i.val j.val) - point (A.label j.val) r (f.mark i.val j.val)) :=
  A.potential_diff f (A.move f tail i.property a r) (fun x y => by simp [point,x,y])

theorem potential_off (tail : Tailed w) (a : f.graph.Adj i j)
    (hi : A.label i.val ≠ r) (hj : A.label j.val ≠ r) :
    A.potential f r (A.label i.val) = A.potential f r (A.label j.val) := by
  rw [A.potential_step f tail a r]
  simp [point,hi,hj]

theorem separates_turn (tail : Tailed w) (across : A.Across f) (a : f.graph.Adj i j)
    (b : f.graph.Adj j k) (flip : (!f.page i.val j.val) = f.page j.val k.val) :
    A.potential f (A.label j.val) (A.label i.val) ≠
      A.potential f (A.label j.val) (A.label k.val) := by
  have h := A.potential_step f tail a (A.label j.val)
  have q := A.potential_step f tail b (A.label j.val)
  simp only [point,ite_eq_right (across _ _ a),ite_eq_right (across _ _ b.symm),
    mark_page,← flip] at h q
  cases e : f.page i.val j.val <;> simp [e] at h q <;> omega

theorem middle (tail : Tailed w) (across : A.Across f) (a : f.graph.Adj i j)
    (b : f.graph.Adj j k) (flip : (!f.page i.val j.val) = f.page j.val k.val)
    {x y z : HPos w} (u : f.graph.Adj x y) (v : f.graph.Adj y z)
    (ix : A.label i.val = A.label x.val) (kz : A.label k.val = A.label z.val) :
    A.label j.val = A.label y.val := by
  by_contra ne
  have h := A.separates_turn f tail across a b flip
  have hx := across i j a
  have hz := across k j b.symm
  rw [ix] at hx h
  rw [kz] at hz h
  exact h ((A.potential_off f tail u hx (Ne.symm ne)).trans (A.potential_off f tail v (Ne.symm ne) hz))

end Arms

namespace Rails.Size.Program.Spine
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {c d : f.graph.ConnectedComponent} (C : B.Spine f c) (D : B.Spine f d)

theorem same_B (t : ℕ) (ht : t ≤ 9) : B.arm (C.v (2*t)) = B.arm (D.v (2*t)) :=
  Fin.ext ((C.b_slot t ht).trans (D.b_slot t ht).symm)

theorem same_A (t : ℕ) (ht : t < 9) : B.arm (C.v (2*t+1)) = B.arm (D.v (2*t+1)) := by
  have e := C.same_B D (t+1) ht
  rw [show 2*(t+1) = 2*t+2 by omega] at e
  exact B.arms.middle f B.tailed (B.across f)
    (C.seg.step (2*t) (by omega)) (C.seg.step (2*t+1) (by omega))
    (C.seg.flip (2*t) (by omega)) (D.seg.step (2*t) (by omega))
    (D.seg.step (2*t+1) (by omega)) (C.same_B D t ht.le) e

theorem same_arm (t : ℕ) (ht : t ≤ 18) : B.arm (C.v t) = B.arm (D.v t) := by
  by_cases h : t % 2 = 0
  · convert C.same_B D (t/2) (by omega) using 2 <;> congr 1 <;> omega
  · convert C.same_A D (t/2) (by omega) using 2 <;> congr 1 <;> omega

theorem same_page (t : ℕ) (ht : t < 18) :
    f.page (C.v t).val (C.v (t+1)).val = f.page (D.v t).val (D.v (t+1)).val := by
  have e := B.arms.contact f (D.v t).property
    (show (D.v (t+1)).val ∈ f.mates (D.v t).val from D.seg.step t ht)
  have h := C.same_arm D t ht.le
  have k := C.same_arm D (t+1) ht
  unfold arm at h k
  rw [← h,← k] at e
  exact B.arms.common_page f B.tailed (B.across f _ _ (C.seg.step t ht))
    (B.arms.contact f (C.v t).property (C.seg.step t ht)) e

theorem synchronized (ne : c ≠ d) (t : ℕ) (ht : t ≤ 18) :
    B.coord (C.v 0) < B.coord (D.v 0) ↔ B.coord (C.v t) < B.coord (D.v t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (ih (by omega)).trans (B.page_compare f (C.seg.step t ht) (D.seg.step t ht)
      (C.same_page D t ht) (by rw [C.same_arm D t (by omega)])
      (C.separate D ne (by omega) (by omega)) (C.separate D ne ht ht))

end Rails.Size.Program.Spine
end SquareHP
