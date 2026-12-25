module

public import SquareFold.DrawingShare

/-! A move table uses compressed lengths. Only the values zero and
two must be exact. Longer distances can absorb arbitrary even slack. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

structure Size (n : ℕ) (d : ℤ) : Prop where
  lower : (n:ℤ) ≤ d
  parity : d%2 = (n:ℤ)%2
  exactSmall : n ≤ 2 → d = n

structure Request (D E U : ℕ) (d e r R : ℤ) (M : ℤ → Prop) : Prop where
  xSize : Size D d
  ySize : Size E e
  tailSize : Size U r
  dx : 2 ≤ D
  dy : 2 ≤ E
  parity : D%2 = E%2
  ev : U%2 = 0
  room : d+(e+r) < R
  oldX : M 0
  oldY : M R
  x : M d
  y : M (R-e)
  z : M (R-(e+r))

/-- In half-contact units, a table gain of 2(j+1) pays j extras
plus a rung subject only to the unit-cap test. -/
def Produces (f g : ℕ) (d b R : ℤ) (M : ℤ → Prop) (v : ℤ) :=
  ∃ j : ℕ, v = 2*((j:ℤ)+1) ∧ Route f g d b R M (j+point (R-d-b))

variable {D E U f g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem Request.sizes (h : Request D E U d e r R M) :
    2 ≤ d ∧ 2 ≤ e ∧ 0 ≤ r ∧ d%2=e%2 ∧ r%2=0 ∧ (U=0 ↔ r=0) ∧
    (U=2 ↔ r=2) ∧ (D=2 ↔ d=2) ∧ (E=2 ↔ e=2) := by
  obtain ⟨⟨_,_,x⟩,⟨_,_,y⟩,⟨_,_,z⟩,_,_,_,_,_⟩ := h
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_,?_,?_⟩
  all_goals omega

theorem Produces.flip (h : Produces f g d e R M v) :
    Produces (Replay.flip f) (Replay.flip g) e d R (fun i => M (R-i)) v := by
  obtain ⟨j,q,t⟩ := h
  exact ⟨j,q,by rw [show R-e-d=R-d-e by omega]; exact t.flip⟩

theorem single_route (q : Route f g d e R M (point (R-d-e))) :
    Produces f g d e R M 2 :=
  ⟨0,rfl,by simpa only [zero_add]⟩

theorem pair_route (q : Route f g d e R M (1+point (R-d-e))) :
    Produces f g d e R M 4 := ⟨1,rfl,q⟩

theorem Request.finish (h : Request D E U d e r R M)
    (q : Route f g d e R M (point (R-d-e))) (hg : flat g)
    (w : west g) (b : r ≠ 2 → east g) (nz : U ≠ 0) :
    Produces f 6 d (e+r) R M 4 := by
  have := h.sizes
  exact pair_route (q.extend hg w b (by omega) (by omega) h.room h.x h.z)

end SquareFold.Drawing
