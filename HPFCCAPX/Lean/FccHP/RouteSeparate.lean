module

public import FccHP.RouteApproach

/-! Disjointness of the approach corridors, including ties in Y. -/
@[expose] public section
namespace FccHP.Route
variable {v u H z d l : ℤ}
open Connect
variable {h r r' z' : ℤ} {p q : Tip} {s : Bool} {x : Site}

theorem Approach.beyond (a : Approach s h H r z p x) (pos : 0 < r) :
    h ≤ plane s x.1 ∧ (plane s x.1 = h → x = p.atPlane s h) := by
  cases s <;> rcases x with ⟨x,y,w⟩ <;> simp [Approach,Ray,plane,Tip.atPlane] at * <;> omega

theorem Approach.below (a : Approach s h H r z p x) (low : p.y < H) :
    x.2.1 ≤ H := by
  unfold Approach Ray at a
  omega

theorem opposite (a : Approach true h H r z p x) (b : Approach false h H r' z' q x)
    (large : 0 < h) (ra : 0 < r) (rb : 0 < r') : False := by
  have aa := (a.beyond ra).1
  have bb := (b.beyond rb).1
  simp [plane] at aa bb
  omega

theorem ranked (a : Approach s h H r z p x) (b : Approach s h H r' z' q x)
    (low : p.y < H) (low' : q.y < H) (diff : p ≠ q) (order : r < r') (levels : q.y ≤ p.y) :
    False := by
  have ne : p.y ≠ q.y ∨ p.z ≠ q.z := by
    cases p; cases q; simp_all; omega
  cases s <;> simp [Approach,Ray,plane] at a b <;> omega

theorem Approach.meet_roof (a : Approach s h H r z p x) (b : Roof u v H z' x)
    (low : p.y < H) :
    x = (plane s (h+r),H,z') := by
  rcases x with ⟨x,y,w⟩
  simp [Approach,Ray,Roof] at *
  omega

theorem Approach.miss_roof (a : Approach s h H r z p x) (b : Roof u v H z' x)
    (low : p.y < H) (du : plane s (h+r) ≠ u)
    (dv : plane s (h+r) ≠ v) : False := by
  have eq := a.meet_roof b low
  rw [eq] at b
  simp [Roof,du,dv] at b

end FccHP.Route
