module

public import HP3D.NeighborPay

/-! Reserve only pairs of run heads. All other directions retain their entire capacity. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def initial (m : Move) (z : Scene) :=
  if F z ∧ F (m.go z) then fare m z else 0
def laterPay (m : Move) (z : Scene) :=
  if F z ∧ F (m.go z) then 0 else fare m z

variable (m : Move) (z : Scene)
theorem initial_pos : 0 ≤ initial m z := by unfold initial; split; exact fare_pos ..; exact le_rfl
theorem later_pos : 0 ≤ laterPay m z := by unfold laterPay; split; exact le_rfl; exact fare_pos ..

theorem fixed_initial : Fixed (initial m) := by
  obtain ⟨c,g,b⟩ := fixed_fare m
  refine ⟨c,g,fun s => ?_⟩
  unfold initial; split; exact b _; rwa [abs_zero]

theorem fixed_later : Fixed (laterPay m) := by
  obtain ⟨c,g,b⟩ := fixed_fare m
  refine ⟨c,g,fun s => ?_⟩
  unfold laterPay; split; rwa [abs_zero]; exact b _

theorem initial_on {w : Move} {s : Scene} (a : F s) (b : F (w.go s)) :
    initial w s = fare w s := ite_eq_left ⟨a,b⟩

open Way
variable (L : Limit)
def totalMeans (f : Move → Field) :=
  2*(mean L (f below) + mean L (f slant)) +
      (mean L (f (other flat)) + mean L (f (other tilt)) + mean L (f (other high)))

theorem allocation : mean L edge = totalMeans L initial + totalMeans L laterPay := by
  have e (v : Move) : mean L (fare v) = mean L (initial v) + mean L (laterPay v) := by
    rw [← add L (fixed_initial v) (fixed_later v)]
    apply congrArg (mean L)
    funext s
    unfold initial laterPay
    split <;> simp
  rw [edge_eq L]
  simp only [e,totalMeans]
  ring

theorem later_nonneg : 0 ≤ totalMeans L laterPay := by
  have e (v : Move) : 0 ≤ mean L (laterPay v) := by
    rw [← const L 0]
    exact compare L (Fixed.const 0) (fixed_later v) (Eventually.of_forall (later_pos v))
  exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (e _) (e _)))
    (add_nonneg (add_nonneg (e _) (e _)) (e _))

end Scene
end
end HP3D.Profile
