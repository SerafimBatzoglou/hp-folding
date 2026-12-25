module

public import HP3D.RunPairs

/-! An eligible directed edge always has a noninitial deletion and an unused unit of capacity. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run

def bothLost (m : Move) (z : Scene) :=
  erased z ∧ erased (m.go z) ∧ ¬(F z ∧ F (m.go z))

def fromRow (z : Scene) := F z ∨ D (ahead.go z) ∨ Late (below.go z)
def upright (z : Scene) := fromRow z ∧ bothLost below z
def skew (z : Scene) := fromRow z ∧ bothLost slant z ∧ ¬S (slant.go z)
def across (w : Way) (z : Scene) := bothLost (other w) z ∧
  (w = .high → (F z ∨ T (below.go z)) ∧ (F ((other w).go z) ∨ T (below.go ((other w).go z))))

variable {m : Move} {z : Scene}
theorem full_pay (h : bothLost m z) : laterPay m z = fare m z := ite_eq_right h.2.2

theorem priced {p : Event} (L : Limit) (e : ∀ᶠ z in bulk, p z → 1 ≤ laterPay m z) :
    prob L p ≤ mean L (laterPay m) := by
  apply compare L (Fixed.flag p) (fixed_later m)
  filter_upwards [e] with z d
  unfold flag; split
  · exact d ‹_›
  exact later_pos ..

variable (L : Limit)

theorem vertical : prob L upright ≤ mean L (laterPay below) := by
  apply priced
  filter_upwards [vertical_pay] with z p d
  rw [full_pay d.2]
  have e := p d.2.1 d.2.2.1
  split at e <;> linarith only [e]

theorem diagonal : prob L skew ≤ mean L (laterPay slant) := by
  apply priced
  filter_upwards [slant_pay] with z p d
  rw [full_pay d.2.1]
  exact p d.2.1.1 d.2.1.2.1 (.inr d.2.2)

theorem side (w : Way) : prob L (across w) ≤ mean L (laterPay (other w)) := by
  apply priced
  filter_upwards [opposite_pay w] with z p d
  rw [full_pay d.1]
  exact p d.1.1 d.1.2.1

def within (z : Scene) := upright z ∨ skew z

theorem within_bound : prob L within ≤ prob L upright + prob L skew := by
  unfold prob
  rw [← add L (Fixed.flag upright) (Fixed.flag skew)]
  apply compare L (Fixed.flag _) ((Fixed.flag _).add (Fixed.flag _))
  filter_upwards with z
  by_cases a : upright z <;> by_cases b : skew z <;> norm_num [flag,within,a,b]

end Run
end Scene
end
end HP3D.Profile
