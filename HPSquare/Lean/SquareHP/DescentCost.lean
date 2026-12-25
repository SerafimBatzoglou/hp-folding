module

public import SquareHP.ReflectBends

/-! Costs in the auxiliary lane numbering used to place the two
    adjustment paths at the eastern descent. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def downCost := arrivalCost (-A.gateR) (-A.dropX) A.lastY (81*A.s.unitZ) (80*A.s.unitZ) A.dropY
def downTail := entryCost (-A.dropX) (-(A.mobileW-3422)) (A.dropY-A.markDrop)
  (41*A.s.unitZ) (40*A.s.unitZ) A.portY

private theorem bend_lengths {D G Y Z M W d : ℤ} {r : ℕ} (i : r ≤ 4)
    (z : 3422 < Z) (k : 2 ≤ d) (a : D-G = 400*Z) (b : D+d < W-3422)
    (m : M < Z) (y : 99*Z < Y) :
    (arrivalCost (-G) (-D) Y (81*Z) (80*Z) (65*Z) r:ℤ) = D-G+Y-66*Z-2*((r:ℤ)-2) ∧
    (entryCost (-D) (-(W-3422)) (65*Z-M) (41*Z) (40*Z) (25*Z) r:ℤ) =
      39*Z-M+W-3422-D+2*((r:ℤ)-2) := by
  unfold arrivalCost entryCost
  omega

theorem drop_lengths (r : ℕ) (i : r ≤ 4) :
    (A.downCost r:ℤ) = A.dropX-A.gateR+A.lastY-66*A.s.unitZ-2*((r:ℤ)-2) ∧
    (A.downTail r:ℤ) = 39*A.s.unitZ-A.markDrop+A.mobileW-3422-A.dropX+2*((r:ℤ)-2) :=
  bend_lengths i A.end_scale.1 A.end_scale.2.1 A.descent_space.2.2.2.1
    A.descent_space.2.2.1 A.short_drop.2 A.last_high

private theorem bend_small {D G Y Z M W F K : ℤ} {r a b : ℕ} (i : r ≤ 4)
    (e : (a:ℤ) = D-G+Y-66*Z-2*((r:ℤ)-2) ∧ (b:ℤ) = 39*Z-M+W-3422-D+2*((r:ℤ)-2))
    (q : D-G = 400*Z) (t : D = F+1400*Z) (u : W < F+1601*Z) (h : Y+2 < 100*Z)
    (y : Y%2 = 0) (m : M%2 = 0) (w : W%2 = 0) (p : D%2 = 0) (z : Z%4 = 0)
    (v : 0 < M) (k : Z ≤ K) :
    (a%2 = 0 ∧ (a:ℤ) ≤ 1000*K) ∧ (b%2 = 0 ∧ (b:ℤ) ≤ 1000*K) := by omega

theorem drop_small : A.Small A.downCost 1000 ∧ A.Small A.downTail 1000 := by
  have b (r : ℕ) (i : r ≤ 4) := bend_small i (A.drop_lengths r i) A.descent_space.2.2.2.1
    (show A.dropX = A.stock.total+1400*A.s.unitZ from rfl) A.mobile_width.2.1
    A.last_height.2.1 A.last_height.2.2 A.mark_even A.mobile_width.2.2 A.descent_space.2.2.2.2
    A.s.unit_even A.short_drop.1 A.length_floor
  exact ⟨fun r i => (b r i).1,fun r i => (b r i).2⟩

namespace Assignment
variable {A} (P : A.Assignment)

def downBill (r : ℕ) := P.finalCost (4-r)+A.downCost r

theorem drop_fans :
    (∃ n S, Fall (-A.dropX) (81*A.s.unitZ) (80*A.s.unitZ) (A.s.lambdaZ/16) n S ∧
      ∀ r, r ≤ 4 → P.downBill r+n r = A.s.J.toNat) ∧
    (∃ n S, Fall (-A.dropX) (41*A.s.unitZ) (40*A.s.unitZ) (A.s.lambdaZ/16) n S ∧
      ∀ r, r ≤ 4 → A.downTail r+n r = A.s.J.toNat) := by
  have t := A.length_floor
  have z := A.end_scale.1
  have l : A.Small P.downBill 10000 := by
    intro r i
    have := P.final_small (4-r) (by omega)
    have := A.drop_small.1 r i
    unfold downBill
    omega
  have h : A.Small A.downTail 10000 := by
    intro r i
    have := A.drop_small.2 r i
    omega
  constructor
  · have w := A.outside_fan l (-A.dropX) (81*A.s.unitZ)
    rwa [show 81*A.s.unitZ-A.s.unitZ = 80*A.s.unitZ by omega] at w
  have w := A.outside_fan h (-A.dropX) (41*A.s.unitZ)
  rwa [show 41*A.s.unitZ-A.s.unitZ = 40*A.s.unitZ by omega] at w

end Assignment
end SquareHP.Rails.Instance
