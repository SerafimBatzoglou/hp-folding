module

public import CubicHP.Install

/-! Induct on the actual interval decomposition. Every event consumes
    the high turn on its left and the low turn on its right. -/
@[expose] public section
namespace CubicHP.Build

def Trio.join (p q t : Trio) : Trio where
  ab := p.ab ++ q.ab ++ t.ab
  bc := p.bc ++ q.bc ++ t.bc
  ac := p.ac ++ q.ac ++ t.ac

theorem Trio.total_join (p q t : Trio) : (p.join q t).total = p.total + q.total + t.total := by
  simp only [join,total,bag_append]
  ac_rfl

variable {b : Rail} {x : ℤ} {r u : Crew} {a d n s l : List ℕ} {p t : Trio}

theorem Installed.more (left : Installed b x r r l l l (passes l) p)
    (fit : r.Fits b) (e : Side)
    (right : Installed b (finish x l + 14) (r.next e) u a d n s t) :
    Installed b x r u (l ++ stroke e .AB :: a) (l ++ stroke e .BC :: d)
      (l ++ 2::n) (passes l ++ 2::s) (p.join (r.bridges b (finish x l) e) t) := by
  obtain ⟨ab,bc,ac⟩ := r.event b (finish x l) fit e
  constructor
  · exact right.perm.trans (r.perm e)
  · rw [finish_join]; exact left.ab.fuse ab right.ab
  · rw [finish_join]; exact left.bc.fuse bc right.bc
  · rw [finish_join]; exact left.ac.fuse ac right.ac
  · rw [Trio.total_join,left.cover,right.cover,Crew.board_next,Crew.board_split,
      ← r.partition b (finish x l) e,finish_join]
    ac_rfl

theorem Program.install (h : Program a d n s) (b : Rail) (x : ℤ) (r : Crew) (fit : r.Fits b) :
    ∃ u p, Installed b x r u a d n s p := by
  induction h generalizing x r with
  | last plain => exact ⟨_,_,r.interval_ok b x _ fit plain⟩
  | @more l a d n s plain e tail ih =>
    obtain ⟨u,t,right⟩ := ih (finish x l+14) (r.next e) (fit.move e)
    exact ⟨_,_,(r.interval_ok b x _ fit plain).more fit e right⟩

end CubicHP.Build
