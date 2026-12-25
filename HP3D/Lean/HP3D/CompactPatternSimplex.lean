module

public import HP3D.CompactPatternAverages
public import HP3D.CompactScanTable

/-! Nonnegative shifted coordinates and the interval cover for the eight tables. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def coords (iso : Bool) (axis : ℕ) (lo b : ℝ) (z : ℕ → ℝ) (j : ℕ) :=
  if j < 10 then simplexPlus z b j else
    20*(rates iso z (j-10)-if j-10 = axis then lo else 0)

variable {z : ℕ → ℝ} {l b : ℝ} {iso : Bool} {axis : ℕ} {lo : ℝ}

theorem rates_bound (t : Middle.Input z l b) (iso : Bool) (a : ℕ) :
    0 ≤ rates iso z a ∧ rates iso z a ≤ 1/20 := by
  obtain ⟨h,u,v,w,x⟩ := limits t
  have f := t.vmax
  unfold rates
  split <;> cases iso <;> (try simp only [ite_true,Bool.false_eq_true,ite_false]) <;>
    constructor <;> linarith only [h,u,v,w,x,f]

theorem records (iso : Bool) (axis : ℕ) (lo : ℝ) (z : ℕ → ℝ) (p : 0 < b) :
    Coordinates (10+routes iso) (routes iso) axis lo (simplexPlus z b)
      (coords iso axis lo b z) (average (mapping iso) (dev z)) := by
  rw [rates_eq]
  refine ⟨le_rfl,fun i hi => ?_,?_,fun a _ => ?_⟩
  · simp [coords,hi]
  · rw [← masses_one z p]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact ite_eq_right (mem_range.mp hi).ne
  simp [coords]

theorem positive {P : ArcId → ℝ} (f : Flow P) (t : Middle.Input (col P) l b)
    (p : 0 < b) (a : lo ≤ rates iso (col P) axis) (j : ℕ) :
    0 ≤ coords iso axis lo b (col P) j := by
  unfold coords
  split
  · exact (extra_simplex f t p).1 j
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  split
  · rename_i e
    exact e.symm ▸ a
  exact (rates_bound t iso _).1

theorem partition (t : Middle.Input z l b) (iso : Bool) (axis : ℕ) :
    (0 ≤ rates iso z axis ∧ rates iso z axis ≤ 3/200) ∨
    (3/200 ≤ rates iso z axis ∧ rates iso z axis ≤ 1/20) := by
  obtain ⟨a,c⟩ := rates_bound t iso axis
  exact (le_total (rates iso z axis) (3/200)).imp (fun h => ⟨a,h⟩) (fun h => ⟨h,c⟩)

end Pattern
end
end HP3D.Profile.Compact
