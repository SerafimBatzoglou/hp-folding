module

public import FccHP.Visit

/-! Every visit has a genuine center, and its two arms determine
the signed alphabet labels by the actual incident pieces. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

theorem middle_HHH {u v : Idx w} (h : i ∈ hs w) (left : u ∈ hs w) (right : v ∈ hs w)
    (lo : u.val+1 = i.val) (hi : v.val = i.val+1) :
    Center i ∧ bonded i = {u,v} := by
  have either (j : Idx w) (e : Along i j) : j = u ∨ j = v := by
    rcases e with a|b
    · exact .inr (Fin.ext (by omega))
    · exact .inl (Fin.ext (by omega))
  constructor
  · refine ⟨h,Finset.eq_empty_of_forall_notMem ?_⟩
    intro j m
    obtain ⟨edge,ne⟩ := mem_alt.mp m
    rcases either j edge with rfl|rfl
    · exact ne ((mem_hs.mp h).trans (mem_hs.mp left).symm)
    · exact ne ((mem_hs.mp h).trans (mem_hs.mp right).symm)
  · ext j
    rw [bonded,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨fun e => either _ e.2,?_⟩
    rintro (rfl|rfl)
    · exact ⟨left,.inr lo⟩
    · exact ⟨right,.inl hi.symm⟩

namespace VisitAt
variable (h : VisitAt w L o a)
include h

theorem arms :
    ∃ x y : Piece w k M, x.start.val = o ∧ y.start.val+1 = o+(L.visit a).length ∧
      x.finish.val+1 = h.mid.val ∧ y.finish.val = h.mid.val+1 ∧
      x.half = L.half a.flip ∧ y.half = L.half a := by
  obtain ⟨l,r⟩ := h.stripes
  obtain ⟨x,nx,lx,rx⟩ := l.incoming (L.lower _) (L.upper _)
  obtain ⟨y,ny,ry,ly⟩ := r.outgoing (L.lower _) (L.upper _)
  exact ⟨x,y,lx,by rw [Alphabet.visit_length]; have := h.mid_val; omega,rx,ly,nx,ny⟩

theorem center : Center h.mid := by
  obtain ⟨x,y,_,_,lo,hi,_⟩ := h.arms
  exact (middle_HHH (mem_hs.mpr h.read_mid) x.black y.black lo hi).1

theorem legs :
    ∃ x y : Piece w k M, L.Leg h.mid x a.flip ∧ L.Leg h.mid y a ∧
      x.start.val = o ∧ y.start.val+1 = o+(L.visit a).length := by
  obtain ⟨x,y,l,r,lo,hi,nx,ny⟩ := h.arms
  have two := (middle_HHH h.center.1 x.black y.black lo hi).2
  have ne : x.finish ≠ y.finish := fun e => by rw [e] at lo; omega
  exact ⟨x,y,⟨nx,y,two,ne,by rw [Tag.flip_flip,ny]⟩,
    ⟨ny,x,by rw [two,Finset.pair_comm],Ne.symm ne,nx⟩,l,r⟩

theorem connects (g : VisitAt w L n t) (adj : o+(L.visit a).length = n) :
    L.Connects h.mid a g.mid t.flip := by
  obtain ⟨_,y,_,hy,_,ry⟩ := h.legs
  obtain ⟨x,_,gx,_,lx,_⟩ := g.legs
  exact ⟨y,x,hy,gx,.inl (ry.trans (adj.trans lx.symm))⟩

end VisitAt
end FccHP
