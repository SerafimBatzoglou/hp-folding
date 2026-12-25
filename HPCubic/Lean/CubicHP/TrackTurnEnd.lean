module

public import CubicHP.TrackZig

/-! The final climb to the first edited pin, followed by a short
reset. The second pin can be real or a dummy. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def capLine (d : ℕ) :=
  Double.join (fun _ => (1,1,0)) d
    (Double.join (fun _ => (1,2,0)) (d+1) (fun _ => (2,2,0)))

def rise (c d : ℕ) :=
  Double.join (arch 1 2 1 1 (-1) (c+1) (d-1)) (d-1) (capLine d)

def turnEnd (a c d : ℕ) := Double.join (zig 0 2 0 (-1) a c) c (rise c d)

def East (p : Site) :=
  (X p = 1 ∧ 1 ≤ Y p ∧ Y p ≤ 2 ∧ Z p ≤ 0) ∨ p = diag 2

def West (p : Site) :=
  X p ≤ 0 ∧ 0 ≤ X p + Y p ∧ X p + Y p ≤ 1 ∧ Z p ≤ 0

def EndRegion (p : Site) := Steps 0 2 0 (-1) p ∨ East p

variable {a b c d : ℕ} {f : Line} {x : Site}

theorem cap_arc (d : ℕ) :
    Arc (capLine d) d (d+2) (1,1,0) (2,2,0) (fun p =>
      p = ((1,1,0) : Site) ∨ p = ((1,2,0) : Site) ∨ p = ((2,2,0) : Site)) := by
  have y := (Arc.one (d+1) (1,2,0)).chain (Arc.one (d+2) (2,2,0)) rfl (by decide)
    (by intro p e v; rw [e] at v; revert v; decide)
  apply (Arc.one d (1,1,0)).chain y rfl (by decide)
  intro p e v
  rw [e] at v
  revert v
  decide

theorem rise_arc (l : c+3 ≤ d) (e : (d-c)%2 = 1) :
    Arc (rise c d) (c+1) (d+2) (1,2,-1) (2,2,0) East := by
  have g := arch_arc 1 2 1 1 (-1) (a := c+1) (b := d-1) (by omega) (by omega) (by decide)
  have k := g.chain (cap_arc d) (by omega) (by decide) (by
    intro p a b
    have := a.2
    rcases b with rfl|rfl|rfl <;> contradiction)
  apply k.region
  intro p v
  rcases v with h|rfl|rfl|rfl
  · left; unfold Columns at h; omega
  · left; decide
  · left; decide
  exact .inr rfl

theorem end_arc (l : a < c) (e : (c-a)%2 = 1) (m : c+3 ≤ d) (n : (d-c)%2 = 1) :
    Arc (turnEnd a c d) a (d+2) (0,2,0) (2,2,0) EndRegion := by
  apply (zig_arc 0 2 0 (-1) l e (by decide)).chain (rise_arc m n) rfl (by decide)
  intro p u v
  have := u.1
  rcases v with h|rfl
  · omega
  contradiction

def extendTurn (f : Line) (b c d : ℕ) := Double.join f b (turnEnd (b+1) c d)

structure Turn (f : Line) (b c d : ℕ) (x : Site) : Prop where
  front : Arc f 0 b (0,0,0) x West
  seam : Adj x (0,2,0)
  left : b+1 < c
  odd : (c-(b+1))%2 = 1
  right : c+3 ≤ d
  out : (d-c)%2 = 1

namespace Turn
variable (h : Turn f b c d x)
include h

theorem arc :
    Arc (extendTurn f b c d) 0 (d+2) (0,0,0) (2,2,0) (fun p => West p ∨ EndRegion p) := by
  apply h.front.chain (end_arc h.left h.odd h.right h.out) rfl h.seam
  intro p u v
  unfold West at u
  rcases v with t|s|rfl
  · unfold Steps at t; omega
  · omega
  contradiction

theorem zone (free : Bool) {i : ℕ} (l : i < d+2) :
    Slab 2 free (extendTurn f b c d i) := by
  have n : extendTurn f b c d i ≠ diag 2 := by
    intro e
    exact l.ne (h.arc.run.simple _ l.le _ le_rfl (e.trans h.arc.stop.symm))
  rcases h.arc.mem i (Nat.zero_le _) l.le with u|u|u|u
  · unfold West at u
    exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · unfold Steps at u
    exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  exact False.elim (n u)

theorem top : extendTurn f b c d c = (0,2,-1) := by
  have := h.left
  rw [extendTurn,Double.join_right _ _ (by omega),turnEnd,Double.join_left _ _ le_rfl]
  exact (zig_arc 0 2 0 (-1) h.left h.odd (by decide)).stop

theorem mid : extendTurn f b c d d = diag 1 := by
  have := h.left
  have := h.right
  rw [extendTurn,Double.join_right _ _ (by omega),turnEnd,Double.join_right _ _ (by omega),
    rise,Double.join_right _ _ (by omega),capLine,Double.join_left _ _ le_rfl]
  rfl

theorem next : extendTurn f b c d (d+1) = (1,2,0) := by
  have := h.left
  have := h.right
  rw [extendTurn,Double.join_right _ _ (by omega),turnEnd,Double.join_right _ _ (by omega),
    rise,Double.join_right _ _ (by omega),capLine,Double.join_right _ _ (by omega),
    Double.join_left _ _ le_rfl]

theorem enter : extendTurn f b c d (b+1) = (0,2,0) := by
  rw [extendTurn,Double.join_right _ _ (by omega)]
  exact (end_arc h.left h.odd h.right h.out).start

end Turn
end CubicHP.Ratio.Slide.Board
