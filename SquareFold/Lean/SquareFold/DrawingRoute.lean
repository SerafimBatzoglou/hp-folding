module

public import SquareFold.DrawingMirror

/-! A local move may be implemented by several tiles. The final
rung scores only if the interval left to fill exceeds one. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

inductive Route : ℕ → ℕ → ℤ → ℤ → ℤ → (ℤ → Prop) → ℕ → Prop where
  | one {f g k : ℕ} {d e R : ℤ} {M : ℤ → Prop}
      (t : Tile f g d e) (i : valid f) (o : valid g)
      (room : d+e < R) (pay : t.Pays R M k) : Route f g d e R M k
  | join {f g h k l : ℕ} {d e p q R : ℤ} {M : ℤ → Prop}
      (a : Route f g d e R M k) (b : Route g h p q (R-d-e) (fun i => M (d+i)) l) :
      Route f h (d+p) (e+q) R M (k+l)

namespace Route
variable {f g k l : ℕ} {d e R r : ℤ} {M : ℤ → Prop}

theorem ends (h : Route f g d e R M k) : valid f ∧ valid g := by
  induction h with
  | one _ i o => exact ⟨i,o⟩
  | join _ _ a b => exact ⟨a.1,b.2⟩

theorem attach (h : Route f g d e R M k)
    (tail : Nonempty (Stack g (R-d-e) (fun i => M (d+i)) l)) :
    Nonempty (Stack f R M (k+l)) := by
  induction h generalizing l with
  | one t _ _ room pay =>
    obtain ⟨s⟩ := tail
    exact ⟨.move t room pay s⟩
  | @join f g h k m d e p q R M a b ia ib =>
    rw [show R-(d+p)-(e+q)=R-d-e-p-q by omega,
        show (fun i => M (d+p+i)) = (fun i => M (d+(p+i))) by funext i; rw [add_assoc]] at tail
    rw [add_assoc]
    exact ia (ib tail)

theorem flip (h : Route f g d e R M k) :
    Route (Replay.flip f) (Replay.flip g) e d R (fun i => M (R-i)) k := by
  induction h with
  | one t i o room pay =>
    exact .one (t.flip i o) (flip_rules i).1 (flip_rules o).1
      (by omega) (t.flip_pays i o room pay)
  | @join f g h k m d e p q R M a b ia ib =>
    rw [show R-d-e=R-e-d by omega] at ib
    have eq : (fun i => M (d+(R-e-d-i))) = (fun i => M (R-(e+i))) := by
      funext i
      rw [show d+(R-e-d-i)=R-(e+i) by omega]
    rw [eq] at ib
    exact .join ia ib

theorem basic (t : Tile f g d e) (i : valid f) (o : valid g)
    (pos : 0 < d ∨ 0 < e) (room : d+e < R) (x : M d) (y : M (R-e)) :
    Route f g d e R M (point (R-d-e)) := by
  apply one t i o room
  simpa only [Finset.card_empty,zero_add] using t.with_rung pos x y ∅ (by simp) (by simp)

theorem extend (h : Route f g d e R M (point (R-d-e)))
    (bg : flat g) (w : west g) (eastRay : r ≠ 2 → east g)
    (hr : 2 ≤ r) (ev : r%2=0) (room : d+(e+r) < R) (x : M d) (y : M (R-(e+r))) :
    Route f 6 d (e+r) R M (1+point (R-d-(e+r))) := by
  have a : M (d+0) := by rwa [add_zero]
  have b : M (d+(R-d-e-r)) := by rwa [show d+(R-d-e-r)=R-(e+r) by omega]
  have step : Route g 6 0 r (R-d-e) (fun i => M (d+i)) (point (R-d-e-r)) :=
    one (turn bg w eastRay hr ev) h.ends.2 (Or.inr (Or.inl rfl)) (by omega)
      (turn_pays (M := fun i => M (d+i)) bg w eastRay hr ev a b)
  have out := h.join step
  rwa [add_zero,show point (R-d-e)=1 by unfold point; split <;> omega,
    show R-d-e-r=R-d-(e+r) by omega] at out

end Route
end SquareFold.Drawing
