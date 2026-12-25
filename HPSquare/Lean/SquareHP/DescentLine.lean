module

public import SquareHP.LastPrefix

/-! The usable width is obtained from the actual printed rail
    lengths. The last descent is beyond all previous right turns. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance)

def mobileW : ℤ := A.plan.S-2400*A.s.unitZ
def dropX := A.stock.total+1400*A.s.unitZ
def dropY := 65*A.s.unitZ

theorem width_formula :
    A.mobileW = A.stock.total+1600*A.s.unitZ+25*A.s.wNat+118*↑(A.s.anchor-31) := by
  unfold mobileW
  rw [A.plan.S_eq]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,A.frames_eq,A.scale_eq,
    show A.plan.size = A.s by rfl]
  omega

theorem mobile_width :
    A.stock.total+1600*A.s.unitZ ≤ A.mobileW ∧ A.mobileW < A.stock.total+1601*A.s.unitZ ∧
    A.mobileW%2 = 0 := by
  have v : A.mobileW%2 = 0 := by
    have e := A.plan.legal_S.2
    unfold mobileW
    omega
  have a : (A.s.anchor:ℤ)*118 ≤ A.s.ordinaryMass := by
    unfold Size.ordinaryMass Size.largest
    omega
  have w := A.s.weight_margin
  have s := A.s.slack_lower
  have g := A.s.slack_gap
  have h : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  have := A.width_formula
  exact ⟨by omega,by omega,v⟩

theorem descent_space :
    0 < A.gateR ∧ A.turnR+2 < A.dropX-A.s.lambdaZ/16 ∧
    A.dropX+A.s.lambdaZ/16 < A.mobileW-3422 ∧
    A.dropX-A.gateR = 400*A.s.unitZ ∧ A.dropX%2 = 0 := by
  have := A.end_scale
  have := A.mobile_width
  have := A.frame_sum
  unfold gateR turnR dropX
  omega

end SquareHP.Rails.Instance
