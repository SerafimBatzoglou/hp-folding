module

public import SquareHP.EastBends

/-! Physical movements at the easternmost column with their actual
    prefix payment and separately pinned sides. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def highZone (r : ℕ) (p : Site) :=
  (A.dropY < p.2 ∨ p = southPort A.dropX A.dropY r) ∧
    A.gateR ≤ p.1 ∧ p.1 ≤ A.dropX+A.s.lambdaZ/16 ∧ p.2 ≤ A.lastY+2 ∧
    (p.1 < A.dropX-A.s.lambdaZ/16 → p.2 = A.lastY+((r:ℤ)-2))

def lowZone (r : ℕ) (p : Site) :=
  (p.2 < A.dropY-A.markDrop ∨ p = southPort A.dropX (A.dropY-A.markDrop) r) ∧
    A.dropX-A.s.lambdaZ/16 ≤ p.1 ∧ p.1 ≤ A.mobileW-3422 ∧ A.portY-2 ≤ p.2 ∧
    (A.dropX+A.s.lambdaZ/16 < p.1 → p.2 = A.portY+((r:ℤ)-2))

theorem drop_space :
    A.gateR+4 < A.dropX ∧ A.gateR < A.dropX-A.s.lambdaZ/16 ∧
    A.dropX+4 < A.mobileW-3422 := by
  have := A.end_scale
  have := A.descent_space.2.2.2.1
  have := A.mobile_width.1
  have e : A.dropX = A.stock.total+1400*A.s.unitZ := rfl
  omega

namespace Assignment
variable {A} (P : A.Assignment)

theorem drop_bends :
    (∃ n U, Bundle (eastPort A.gateR A.lastY) (southPort A.dropX A.dropY) n U ∧
      (∀ r, r ≤ 4 → P.finalCost r+n r = A.s.J.toNat) ∧
      ∀ r, r ≤ 4 → ∀ p, U r p → A.highZone r p) ∧
    (∃ V, Bundle (southPort A.dropX (A.dropY-A.markDrop))
      (eastPort (A.mobileW-3422) A.portY) (fun _ => A.s.J.toNat) V ∧
      ∀ r, r ≤ 4 → ∀ p, V r p → A.lowZone r p) := by
  obtain ⟨⟨n,S,u,e⟩,⟨m,T,v,f⟩⟩ := P.drop_fans
  have z := A.levels_room.1
  have w := A.drop_space
  have d := A.end_scale.2.1
  constructor
  · have h := A.last_high
    obtain ⟨U,b,g⟩ := u.east_in w.1 w.2.1 (show 81*A.s.unitZ+4 < A.lastY by omega)
      (by omega) (show A.dropY < 80*A.s.unitZ by unfold dropY; omega) d
    refine ⟨_,_,b,?_,g⟩
    intro r i
    have t := e (4-r) (by omega)
    unfold downBill at t
    rw [show 4-(4-r) = r by omega,Nat.add_assoc] at t
    exact t
  have h := A.short_drop
  obtain ⟨V,b,g⟩ := v.east_out w.2.2 A.descent_space.2.2.1
    (show 41*A.s.unitZ < A.dropY-A.markDrop by unfold dropY; omega) (by omega)
    (show A.portY+4 < 40*A.s.unitZ by unfold portY; omega) d
  exact ⟨_,b.recost (fun r _ => f (4-r) (by omega)),g⟩

end Assignment
end SquareHP.Rails.Instance
