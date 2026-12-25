module

public import HP3D.StripBid

/-! Compute legal transitions and the bridge payment solely from the binary sequence and the two panel descriptions. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour
namespace Panel

def legal (p q : Panel) (f : Flags) :=
  Bend.allowed p.y q.x ∧ f≠[] ∧ (p.y<q.x → f≠[false])

def special (p q : Panel) : Flags → ℕ
  | [a,b] => p.bonus q a b
  | _ => 0

def toll (p q : Panel) (f : Flags) := max (plainCost f) (p.special q f)

variable {p q : Panel} {w : Gaps} {r : ℕ}

theorem can_pay (a : p.ready) (b : q.ready) (h : p.legal q (flags w))
    (e : r ≤ p.across q + p.toll q (flags w)) : Connect p q w r := by
  obtain ⟨g,u,v⟩ := h
  have t : 0<w.length := by simpa [flags,List.length_pos_iff] using u
  have y : (p.y:ℤ)<q.x → 2 ≤ Lower.span w := by
    intro i
    have j := mt (flags_span w).mp (v (by omega))
    have := Sweep.span_le w
    omega
  rw [toll,plain_eq] at e
  by_cases c : p.special q (flags w) ≤ due w
  · rw [max_eq_left c] at e
    exact Connect.basic a b g t y e
  rw [max_eq_right (by omega)] at e
  match w with
  | [x,z] => exact Connect.pair a b g e
  | [] => contradiction
  | [_] =>
    change ¬ 0 ≤ due _ at c
    exact (c (Nat.zero_le _)).elim
  | _::_::_::_ =>
    change ¬ 0 ≤ due _ at c
    exact (c (Nat.zero_le _)).elim

end Panel
end Detour

end HP3D.Profile.Runs.Strip
