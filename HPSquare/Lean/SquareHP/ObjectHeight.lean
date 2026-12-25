module

public import SquareHP.ObjectWidth

/-! Vertical placement in the mobile strip. The printed scale makes
    all centers even, including the quarter-gap and half-label terms. -/
@[expose] public section
namespace SquareHP.Rails
open Strip

def Size.frameY (s : Size) := 44*s.unitZ + s.lambdaZ/4

theorem Size.lambda_fine (s : Size) : s.lambdaZ%32 = 0 := by
  unfold lambdaZ etaZ
  rw [mul_assoc ((10:ℤ)^67)]
  omega

theorem Size.frame_level (s : Size) :
    s.frameY%2 = 0 ∧ 4*s.frameY = 176*s.unitZ+s.lambdaZ := by
  have := s.lambda_fine
  unfold frameY
  omega

namespace Instance.Assignment
variable {A : Instance} (P : A.Assignment) {i : ℕ}

def floorY (i : ℕ) :=
  if i ∈ A.stock.T then 74*A.s.unitZ + A.stock.code (P.label i) + 3*(A.s.lambdaZ/4)
  else 165*(A.s.unitZ/2)

def peak (i : ℕ) :=
  if i ∈ A.stock.T then 13*A.s.unitZ - A.stock.code (P.label i)/2 - A.s.lambdaZ
  else 17*A.s.unitZ/2

def level (i : ℕ) := P.floorY i + P.peak i
def roofY (i : ℕ) := P.level i + P.peak i

theorem radius_cap (m : i ∈ A.objects) (g : ℕ) :
    A.stock.rad (P.label i) g ≤ P.peak i := by
  rcases Finset.mem_union.mp m with h|h
  · have u : Label A.s.unitZ (A.stock.code (P.label i)) := A.numeric (P.destination h)
    have a := u.lower
    have b := u.upper
    have p : 0 < A.s.unitZ := A.fixed.scale.pos
    have q : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
    rw [(P.token_data h).2,peak,ite_eq_left h]
    unfold tokenRad
    split_ifs <;> omega
  rw [(P.cover_data h).2,peak,ite_eq_right (A.fixed.not_token h),coverRad]

theorem levels (i : ℕ) :
    P.level i%2 = 0 ∧ 86*A.s.unitZ < P.level i ∧ P.level i < 92*A.s.unitZ ∧
    74*A.s.unitZ ≤ P.floorY i ∧ P.roofY i + A.s.lambdaZ ≤ 100*A.s.unitZ ∧
    2*P.peak i ≥ 17*A.s.unitZ := by
  have p : 0 < A.s.unitZ := A.fixed.scale.pos
  have q : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  have v : 0 < A.s.lambdaZ := by have := A.s.eta_pos; unfold Size.lambdaZ; omega
  have := A.s.unit_eight
  have := A.s.lambda_fine
  unfold roofY level floorY peak
  split
  next h =>
    have u : Label A.s.unitZ (A.stock.code (P.label i)) := A.numeric (P.destination h)
    have := u.lower
    have := u.upper
    have := u.even
    omega
  omega

theorem support (m : i ∈ A.objects) (g : ℕ) (lo : P.fromBar i ≤ g) (hi : g < P.toBar i) :
    2*(A.s.frameY + A.stock.rad (P.host i) g)+A.s.lambdaZ ≤ 2*P.floorY i := by
  have y := A.s.frame_level.2
  unfold floorY
  split
  next h =>
    rw [P.well_bars h g lo hi]
    have := A.s.lambda_fine
    omega
  have f := P.host_frame m
  obtain ⟨x,u,z⟩ := A.fixed.labels f
  have e : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  have b : 0 < A.s.unitZ := A.fixed.scale.pos
  have w := P.bar_range i
  have maxRad : A.stock.rad (P.host i) g ≤ 38*A.s.unitZ := by
    have x₀ : 1000*A.stock.code (A.stock.x (P.host i)) ≤ A.s.unitZ := x.upper
    have u₀ : 1000*A.stock.code (A.stock.y (P.host i)) ≤ A.s.unitZ := u.upper
    have z₀ : 1000*A.stock.code (A.stock.z (P.host i)) ≤ A.s.unitZ := z.upper
    rw [Inventory.rad,ite_eq_left f,frameRad]
    rw [show A.stock.Z = A.s.unitZ by rfl]
    split_ifs <;> omega
  have := A.s.unit_eight
  omega

end Instance.Assignment
end SquareHP.Rails
