module

public import FccHP.WordChecks

/-! Within one visit the middle is the only center. All letters,
including the two outer P tips, pass the piece tests. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

namespace VisitAt
variable (h : VisitAt w L o a)
include h

theorem prefix_ok : Prefix 512 h.mid := by
  have long : 5000 ≤ L.half a := L.large.trans (L.lower _)
  have := h.room
  have := h.mid_val
  refine ⟨h.center,by omega,?_⟩
  intro j l lo eq hi
  exact h.stripes.2.letters.alternates (by omega) eq (by omega)

theorem checked_mid : Checked k M h.mid := by
  obtain ⟨x,y,_,_,lo,hi,_,_⟩ := h.arms
  obtain ⟨l,r⟩ := h.stripes
  have lx : LongTip k x.finish := (l.from_right lo).shorten (L.lower _)
  have ly : LongTip k y.finish := (r.from_left hi).shorten (L.lower _)
  have no : ¬Tip h.mid := by simp [Tip,h.center.2]
  have e := (middle_HHH h.center.1 x.black y.black lo hi).2
  have ne : x.finish ≠ y.finish := fun eq => by rw [eq] at lo; omega
  refine ⟨fun _ => h.prefix_ok,⟨?_,fun t => (no t).elim⟩,fun _ t => (no t).elim,?_⟩
  · intro _
    rw [e,Finset.card_pair ne]
    refine ⟨rfl,?_⟩
    intro z m
    rw [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact lx
    · exact ly
  · intro b
    exact (b.ne_empty h.center.2).elim

theorem inspect (lo : o ≤ i.val) (hi : i.val < o+(L.visit a).length) :
    Checked k M i ∧ (Center i ↔ i = h.mid) := by
  obtain ⟨x,y,xo,ye,xe,yo,_,_⟩ := h.arms
  obtain ⟨l,r⟩ := h.stripes
  rcases lt_trichotomy i.val h.mid.val with b|b|b
  · have mem : i ∈ x.letters := x.contains (.inl (by omega))
    exact ⟨x.checked mem h.center (.inl xe) ((l.from_right xe).shorten (L.lower _)),
      ⟨fun c => (x.no_center mem c).elim,by rintro rfl; exact h.center⟩⟩
  · rw [Fin.ext b]
    exact ⟨h.checked_mid,iff_of_true h.center rfl⟩
  · have mem : i ∈ y.letters := y.contains (.inr (by omega))
    exact ⟨y.checked mem h.center (.inr yo.symm) ((r.from_left yo).shorten (L.lower _)),
      ⟨fun c => (y.no_center mem c).elim,by rintro rfl; exact h.center⟩⟩

theorem mid_between : o ≤ h.mid.val ∧ h.mid.val < o+(L.visit a).length := by
  rw [h.mid_val,Alphabet.visit_length]; omega

end VisitAt
end FccHP
