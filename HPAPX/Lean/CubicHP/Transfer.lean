module

public import CubicHP.Anchor

/-! Transport an oriented triple through a straight gate and identify
    the unique center across a change of supply interval. -/
@[expose] public section
namespace CubicHP.Spell
open Fold
variable {g m d b q : ℕ} {ss : List Strand} {s : Strand}
  {f : Fold (word g m ss)} {i j : Idx (word g m ss)}
  {x n t : Site}

theorem Occurs.tips (a : Occurs i d s b) (c : f.Ready 53 (f.pos i)) :
    f.Three (outTip f i) (axisAt f i) ∧ f.Three (inTip f i) (-axisAt f i) := by
  have p := a.pose c
  have := a.coord
  have e : f.pt (i.val-2+2) = f.pos i := f.pt_eq (by omega)
  have l := p.start
  have r := p.stop
  rw [f.hi_mid,e] at l
  rw [p.lo_mid,e] at r
  exact ⟨l,r⟩

theorem Occurs.arrive (a : Occurs i d s b) (c : f.Ready 53 (f.pos i))
    (tri : f.Three x (-n)) (eq : inTip f i = x) :
    axisAt f i = n ∧ outTip f i = back x (-n) := by
  subst x
  have h := (a.tips c).2
  have r := c.clean.move (s := 1) h.1.unit
  have dir := neg_injective (h.1.unique tri.1 (syntax_word ..) (r.here h.1.occ))
  refine ⟨dir,?_⟩
  rw [outTip,inTip,back,dir,neg_neg]
  abel

theorem Occurs.arrive_rev (a : Occurs i d s b) (c : f.Ready 53 (f.pos i))
    (tri : f.Three x (-n)) (eq : outTip f i = x) :
    -axisAt f i = n ∧ inTip f i = back x (-n) := by
  subst x
  have h := (a.tips c).1
  have r := c.clean.move (s := 1) h.1.unit
  have dir := h.1.unique tri.1 (syntax_word ..) (r.here h.1.occ)
  refine ⟨by rw [dir,neg_neg],?_⟩
  rw [outTip,inTip,back,dir,neg_neg]
  abel

theorem Spoke.tip (p : Spoke f i j) :
    ∃ t, Across (-axisAt f j) t ∧ outTip f i = inTip f j+t := by
  obtain ⟨t,h,e⟩ := p.side
  rw [p.dir] at h
  exact ⟨t,h,by rw [outTip,inTip,p.dir,e,add_right_comm]⟩

theorem Cross.center_of_spoke (cross : Cross f x n) (p : Spoke f i j)
    (ctr : Center f (inTip f j)) (tr : Across n t) (dir : axisAt f i = n)
    (eq : outTip f i = x+t) : -axisAt f j = n ∧ inTip f j = x := by
  have h := p.dir.symm.trans dir
  obtain ⟨v,u,a⟩ := p.tip
  rw [h] at u
  have k : Center f (x+t+ -v) := by rw [← eq,a,add_neg_cancel_right]; exact ctr
  obtain rfl := neg_injective (cross.unique t tr _ u.flip k)
  exact ⟨h,add_right_cancel (a.symm.trans eq)⟩

end CubicHP.Spell
