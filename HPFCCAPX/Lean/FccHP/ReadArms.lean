module

public import FccHP.AlternatingBlock

/-! Construct both kinds of maximal piece at their full-word
offsets, with no restriction on the letters beyond the guards. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

theorem LongTip.shorten (h : LongTip n i) (le : k ≤ n) : LongTip k i := by
  refine ⟨h.one,?_,fun r t => h.chain r (by omega)⟩
  have := h.room
  by_cases d : toRight i
  · rw [ite_eq_left d] at this ⊢; omega
  · rw [ite_eq_right d] at this ⊢; omega

namespace Stripe

theorem incoming (h : Stripe w o n P) (lo : k ≤ n) (hi : 2*n ≤ M) :
    ∃ b : Piece w k M, b.half = n ∧ b.start.val = o ∧ b.finish.val+1 = o+2*n := by
  have pos := h.pos
  have room := h.room
  let x : Idx w := ⟨o,by omega⟩
  have chain := h.from_left (i := x) rfl
  have white : x ∉ hs w := by
    rw [mem_hs,h.letters.first_pair pos x rfl]; simp
  have last : (arm x (2*n-1)).val+1 = o+2*n := by
    rw [chain.right (h.first (i := x) rfl).2 (by omega)]
    dsimp [x]; omega
  have black := mem_hs.mpr (h.letters.last_pair pos _ last)
  exact ⟨⟨x,n,pos,lo,hi,chain,white,black,(h.last last).1⟩,rfl,rfl,last⟩

theorem outgoing (h : Stripe w o n H) (lo : k ≤ n) (hi : 2*n ≤ M) :
    ∃ b : Piece w k M, b.half = n ∧ b.start.val+1 = o+2*n ∧ b.finish.val = o := by
  have pos := h.pos
  have room := h.room
  let x : Idx w := ⟨o+2*n-1,by omega⟩
  have endx : x.val+1 = o+2*n := by dsimp [x]; omega
  have chain := h.from_right endx
  have white : x ∉ hs w := by
    rw [mem_hs,h.letters.last_pair pos x endx]; simp [Letter.swap]
  have last : (arm x (2*n-1)).val = o := by
    have := chain.left (h.last endx).2 (show 2*n-1 < 2*n by omega)
    omega
  have black := mem_hs.mpr (h.letters.first_pair pos _ last)
  exact ⟨⟨x,n,pos,lo,hi,chain,white,black,(h.first last).1⟩,rfl,endx,last⟩

end Stripe
end FccHP
