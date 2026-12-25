module

public import HP3D.CompactPatternRow

/-! One formula for all coordinate shifts and for constant or affine individual prices. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def move (k axis : ℕ) (lo : ℝ) (d L D : Kernel) : Kernel :=
  foldPair (half fun i j => focus D i j + route k axis lo (directional d L i) j)

def invoice (k axis : ℕ) (lo : ℝ) (b : Offers) (E : Fin 67 → Kernel)
    (r : Fin 67) : Kernel :=
  foldPair (half fun i j => E r i j + route k axis lo (b r) j)

variable {n k axis : ℕ} {lo : ℝ} {p q A : ℕ → ℝ}

theorem Coordinates.shifted (c : Coordinates n k axis lo p q A) (d L D : Kernel) :
    Shifted n 10 k p q A d L D (move k axis lo d L D) := by
  rw [Shifted,move,c.rows,← c.focus_eval,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← c.route_eval]
  simp only [contract,mul_add,sum_add_distrib]

theorem Coordinates.paid (c : Coordinates n k axis lo p q A)
    (b : Offers) (E : Fin 67 → Kernel) :
    Paid n k p q A b (fun r i => contract n q (E r i)) (invoice k axis lo b E) := by
  intro r
  rw [invoice,c.rows]
  apply sum_congr rfl
  intro i _
  rw [perRun,← c.route_eval]
  simp only [contract,mul_add,sum_add_distrib]

end Pattern
end
end HP3D.Profile.Compact
