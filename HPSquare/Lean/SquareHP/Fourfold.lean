module

public import SquareHP.MobileOffsets

/-! The PASSES scale gives stronger divisibility than is needed for
    activation alone. Each half of an internal movement is even. -/
@[expose] public section
namespace SquareHP.Rails

theorem Size.unit_eight (s : Size) : s.unitZ % 8 = 0 := by
  rw [s.factor_Z,mul_assoc]
  omega

theorem Size.lambda_four (s : Size) : s.lambdaZ % 4 = 0 := by
  have := s.eta_even
  unfold lambdaZ
  omega

namespace Instance
variable (A : Instance) {i j : ℕ}

theorem code_eight (k : ℕ) : A.stock.code k % 8 = 0 := by
  change ((((k-A.s.m:ℕ):ℤ)+1)*A.s.tauZ) % 8 = 0
  rw [Size.tauZ,Size.lambdaZ,show (100:ℤ)*(10*A.s.etaZ) = 1000*A.s.etaZ by omega,
    mul_comm,mul_assoc]
  omega

theorem frame_four {Z x y z : ℤ} (u : Z % 8 = 0) (a : x % 8 = 0)
    (b : y % 8 = 0) (c : z % 8 = 0) (j : ℕ) : Strip.frameRad Z x y z j % 4 = 0 := by
  unfold Strip.frameRad
  split_ifs <;> omega

theorem token_four {Z L t : ℤ} (u : Z % 8 = 0) (v : L % 4 = 0) (w : t % 8 = 0)
    (j : ℕ) : Strip.tokenRad Z L t j % 4 = 0 := by
  unfold Strip.tokenRad
  split_ifs <;> omega

theorem fourfold (i j : ℕ) : A.stock.rad i j % 4 = 0 := by
  have u : A.stock.Z % 8 = 0 := A.s.unit_eight
  have v : A.stock.L % 4 = 0 := A.s.lambda_four
  unfold Strip.Inventory.rad
  split
  · exact frame_four u (A.code_eight _) (A.code_eight _) (A.code_eight _) j
  split
  · exact token_four u v (A.code_eight i) j
  unfold Strip.coverRad
  omega

def flat (j : ℕ) := A.stock.rad (A.owner j) (A.offset j)

theorem flat_at (h : j < A.stock.len i) : A.flat (A.start i+j) = A.stock.rad i j := by
  rw [flat,A.offset_start h,A.owner_start h]

theorem flat_bounds (h : j < A.s.groups) :
    17*A.s.unitZ ≤ 2*A.flat j ∧ A.flat j ≤ 44*A.s.unitZ ∧ A.flat j % 4 = 0 := by
  have a := A.fixed.radius (A.address h).1 (A.offset j)
  exact ⟨a.1,a.2.1,A.fourfold _ _⟩

theorem frame_sum :
    0 ≤ A.stock.total ∧ A.stock.total ≤ 1000*(A.s.m:ℤ)*A.s.unitZ ∧ A.stock.total % 4 = 0 := by
  have b := A.fixed.total_bounds
  rw [A.counts.1] at b
  change 688*A.s.unitZ*A.s.m ≤ _ ∧ _ ≤ 689*A.s.unitZ*A.s.m ∧ _ at b
  have u : 0 ≤ A.s.unitZ := A.fixed.scale.pos.le
  have v := mul_nonneg u (show (0:ℤ) ≤ A.s.m by omega)
  rw [mul_assoc,mul_assoc] at b
  rw [mul_assoc,mul_comm (A.s.m:ℤ)]
  omega

end Instance
end SquareHP.Rails
