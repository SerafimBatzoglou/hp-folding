module

public import FccHP.RouteRoof

/-! One approach to the elevated crossing. The X coordinate
moves outward by the rank, then stays fixed. -/
@[expose] public section
namespace FccHP.Route
variable {v u H z d l : ℤ}
open Connect

structure Tip where
  y : ℤ
  z : ℤ
  deriving DecidableEq

def plane (right : Bool) (h : ℤ) : ℤ := if right then h else -h

variable {h r : ℤ} {p : Tip} {s : Bool}

def Tip.atPlane (p : Tip) (s : Bool) (h : ℤ) : Site := (plane s h,p.y,p.z)

def Ray (s : Bool) (h r : ℤ) (p : Tip) (x : Site) :=
  h ≤ plane s x.1 ∧ plane s x.1 ≤ h+r ∧ x.2.1 = p.y ∧ x.2.2 = p.z

def Approach (s : Bool) (h H r z : ℤ) (p : Tip) (x : Site) :=
  Ray s h r p x ∨ x.1 = plane s (h+r) ∧
    ((p.y ≤ x.2.1 ∧ x.2.1 ≤ H ∧ x.2.2 = p.z) ∨ (x.2.1 = H ∧ p.z ≤ x.2.2 ∧ x.2.2 ≤ z))

def cost (H r z : ℤ) (p : Tip) := r+(H-p.y)+(z-p.z)

theorem ray (s : Bool) (h : ℤ) (p : Tip) (pos : 0 < r) :
    Connect (p.atPlane s h) (p.atPlane s (h+r)) r (Ray s h r p) := by
  cases s
  · have a := (xline (-(h+r)) p.y p.z (-h) (by omega)).flip
    rw [show -h - -(h+r) = r by omega] at a
    exact a.mono (by intro x; simp [Ray,plane]; omega)
  · have a := xline h p.y p.z (h+r) (by omega)
    rw [show h+r-h = r by omega] at a
    exact a.mono (by intro x; simp [Ray,plane])

theorem approach (s : Bool) (h : ℤ) (pos : 0 < r) (low : p.y < H) (inward : p.z < z) :
    Connect (p.atPlane s h) (plane s (h+r),H,z) (cost H r z p) (Approach s h H r z p) := by
  have a := ray s h p pos
  have b := yline (plane s (h+r)) p.y p.z H low.le
  have c := zline (plane s (h+r)) H p.z z inward.le
  have ab := a.join b (by rintro ⟨x,y,w⟩; simp [Ray,Tip.atPlane]; omega)
  have abc := ab.join c (by rintro ⟨x,y,w⟩; simp [Ray]; omega)
  exact abc.mono (by rintro ⟨x,y,w⟩; simp [Approach]; tauto)

end FccHP.Route
