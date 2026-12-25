module

public import FccHP.Zig

/-! A full pair string bounded on either side by the same color
or the end of the word. Both endpoint tips are maximal. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

structure Stripe (w : Word) (o n : ℕ) (c : Letter) : Prop where
  pos : 0 < n
  letters : Prints w o (pairs c n)
  left : Preceded w o c
  right : Followed w (o+2*n) c.swap

namespace Stripe
variable {c : Letter} (h : Stripe w o n c)
include h

theorem room : o+2*n ≤ w.length := by simpa using h.letters.room

theorem first (e : i.val = o) : Tip i ∧ toRight i := by
  have := h.room
  have := h.pos
  let j : Idx w := ⟨o+1,by omega⟩
  have step : i.val+1 = j.val := by rw [e]
  have edge := h.letters.alternates e.ge step (by omega)
  refine ⟨?_,j,edge,step⟩
  apply Finset.card_eq_one.mpr
  refine ⟨j,Finset.ext (fun r => ?_)⟩
  rw [Finset.mem_singleton]
  refine ⟨fun b => ?_,by rintro rfl; exact edge⟩
  obtain ⟨l|l,ne⟩ := mem_alt.mp b
  · exact Fin.ext (by omega)
  · exact (ne ((h.letters.first_pair h.pos i e).trans (h.left r (by omega)).symm)).elim

theorem last (e : i.val+1 = o+2*n) : Tip i ∧ ¬toRight i := by
  have := h.pos
  let j : Idx w := ⟨i.val-1,by omega⟩
  have step : j.val+1 = i.val := by dsimp [j]; omega
  have edge := alt_symm (h.letters.alternates (by omega) step (by omega))
  have back (r : Idx w) (b : r ∈ alt i) : r = j := by
    obtain ⟨l|l,ne⟩ := mem_alt.mp b
    · exact (ne ((h.letters.last_pair h.pos i e).trans (h.right r (by omega)).symm)).elim
    · exact Fin.ext (by omega)
  constructor
  · apply Finset.card_eq_one.mpr
    refine ⟨j,Finset.ext (fun r => ?_)⟩
    rw [Finset.mem_singleton]
    exact ⟨back r,by rintro rfl; exact edge⟩
  · rintro ⟨r,b,d⟩
    rw [back r b] at d
    omega

theorem from_left (e : i.val = o) : LongTip n i := by
  obtain ⟨tip,d⟩ := h.first e
  have := h.room
  refine ⟨tip,by rw [ite_eq_left d]; omega,?_⟩
  intro t lt
  have step (a : ℕ) (ha : a < 2*n) : (arm i a).val = o+a := by
    simp [arm,d,e,show o+a < w.length by omega]
  have := step t (by omega)
  have := step (t+1) lt
  exact h.letters.alternates (by omega) (by omega) (by omega)

theorem from_right (e : i.val+1 = o+2*n) : LongTip n i := by
  obtain ⟨tip,d⟩ := h.last e
  refine ⟨tip,by rw [ite_eq_right d]; omega,?_⟩
  intro t lt
  have step (a : ℕ) (ha : a < 2*n) : (arm i a).val+a = i.val := by
    simp [arm,d,show i.val-a < w.length by omega]
    omega
  have := step t (by omega)
  have := step (t+1) lt
  exact alt_symm (h.letters.alternates (by omega) (by omega) (by omega))

end Stripe
end FccHP
