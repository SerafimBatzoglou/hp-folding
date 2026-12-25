module

public import CubicHP.Bridge

/-! Straight joins forced simultaneously by the three reserved P planes. -/
@[expose] public section
namespace CubicHP
open Letter

variable {w : Word} {i p q r j : Idx w} {f : Fold w} {n : Site}

theorem Bridge.first (b : Bridge i p q r j) (s : Syntax w)
    (a : f.Face (f.pos i) n) (cl : f.Clean 0 (f.pos i)) :
    f.pos p = f.pos i+n := by
  obtain ⟨u,hu,iu,e⟩ := a.private s (cl.here a.occ)
  rw [s.unique_P b.start b.ip b.pP iu hu,e]

theorem Bridge.second (b : Bridge i p q r j) (s : Syntax w)
    (a : f.Face (f.pos i) n) (d : f.Ready 2 (f.pos i)) :
    f.pos q = f.pos p+n := by
  apply Fold.advance (f.adj_of_along b.pq)
  · rw [b.first s a d.clean.weaken,add_neg_cancel_right]
    intro e
    have bad := b.qP
    rw [f.unique e,mem_hs.mp b.start] at bad
    contradiction
  · intro t tr e
    have a' := a.shift s d.clean tr
    obtain ⟨k,l,_,_,_,b',_,ep⟩ := a'.bridge s (d.move (b := 1) tr.unit)
    rw [b.first s a d.clean.weaken,add_right_comm,← ep] at e
    have step := along_symm b'.ip
    rw [← f.unique e] at step
    have bad := b.center k step
    rw [mem_hs.mp b'.start] at bad
    contradiction

theorem Bridge.third (b : Bridge i p q r j) (s : Syntax w)
    (a : f.Face (f.pos i) n) (d : f.Ready 3 (f.pos i)) :
    f.pos r = f.pos q+n := by
  apply Fold.advance (f.adj_of_along b.qr)
  · rw [b.second s a d.weaken,add_neg_cancel_right]
    exact fun e => b.distinct (f.unique e).symm
  · intro t tr e
    have a' := a.shift s d.clean.weaken tr
    have d' : f.Ready 2 (f.pos i + t) := d.move tr.unit
    obtain ⟨k,l,m,_,_,b',ek,ep⟩ := a'.bridge s d'
    have eq := b'.second s (by rw [ek]; exact a') (by rw [ek]; exact d')
    rw [b.second s a d.weaken,b.first s a d.clean.weaken,add_right_comm,
        add_right_comm (f.pos i) n t,← ep,← eq] at e
    have step := b.rj
    rw [f.unique e] at step
    have bad := b'.center j step
    rw [mem_hs.mp b.stop] at bad
    contradiction

theorem Bridge.fourth (b : Bridge i p q r j) (s : Syntax w)
    (a : f.Face (f.pos i) n) (d : f.Ready 4 (f.pos i)) :
    f.pos j = f.pos r+n := by
  apply Fold.advance (f.adj_of_along b.rj)
  · rw [b.third s a d.weaken,add_neg_cancel_right]
    intro e
    have bad := mem_hs.mp b.stop
    rw [f.unique e,b.qP] at bad
    contradiction
  · intro t tr e
    have a' := a.shift s d.clean.weaken tr
    have d' : f.Ready 3 (f.pos i + t) := d.move tr.unit
    obtain ⟨k,l,m,u,_,b',ek,ep⟩ := a'.bridge s d'
    have eq := b'.second s (by rw [ek]; exact a') (by rw [ek]; exact d'.weaken)
    have er := b'.third s (by rw [ek]; exact a') (by rw [ek]; exact d')
    rw [b.third s a d.weaken,b.second s a d.weaken,b.first s a d.clean.weaken,
        add_right_comm,add_right_comm (f.pos i+n) n t,
        add_right_comm (f.pos i) n t,← ep,← eq,← er] at e
    have bad := mem_hs.mp b.stop
    rw [f.unique e,b'.rP] at bad
    contradiction

/-- The gap ends at the next face with exactly the opposite normal. -/
theorem Bridge.straight (b : Bridge i p q r j) (s : Syntax w)
    (a : f.Face (f.pos i) n) (d : f.Ready 4 (f.pos i)) :
    f.pos p = f.pos i+n ∧ f.pos q = f.pos p+n ∧ f.pos r = f.pos q+n ∧
    f.pos j = f.pos r+n ∧ f.Face (f.pos j) (-n) := by
  have e := b.fourth s a d
  refine ⟨b.first s a d.clean.weaken,b.second s a d.weaken,b.third s a d.weaken,e,
    Fold.occupied_pos.mpr b.stop,dir_neg a.unit,?_⟩
  rw [e, add_neg_cancel_right, Fold.occupied_pos,mem_hs,b.rP]
  decide

end CubicHP
