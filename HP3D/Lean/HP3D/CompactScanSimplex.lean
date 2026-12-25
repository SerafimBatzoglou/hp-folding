module

public import HP3D.CompactScanMass
public import HP3D.CompactMiddleFrame

/-! Common ten masses for both scans, including the two constant-cycle cases. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def dev (z : ℕ → ℝ) (k : ℕ) : ℝ := Dual.amount z (terms k)

def supply (z : ℕ → ℝ) (k : ℕ) : ℝ := dev z (15+k)

theorem nonneg_cost (i : Fin 67) {k : ℕ} (l : k < 7) : 0 ≤ pattern i (15+k) := by
  have a : ∀ j : Fin 67, ∀ t : Fin 7, 0 ≤ entry j.val (15+t.val) := by decide +kernel
  apply div_nonneg _ (count_pos i).le
  exact_mod_cast a i ⟨k,l⟩

theorem supply_nonneg {p : ArcId → ℝ} (h : Flow p) {k : ℕ} (l : k < 7) :
    0 ≤ supply (col p) k := by
  obtain ⟨α,t⟩ := decomposition h
  exact le_trans (sum_nonneg fun i _ => mul_nonneg (t.nonneg i) (nonneg_cost i l)) (t.capacity k l)

def mean (z : ℕ → ℝ) (k : ℕ) := (z k+z (286+k))/2
def groups (z : ℕ → ℝ) := z 3-(Merge.loss z 0+Merge.loss z 286)/2

def masses (z : ℕ → ℝ) (b : ℝ) : ℕ → ℝ
  | 0 => 1-z 2/b
  | 1 => groups z/b
  | 2 => (z 2-z 1-groups z-mean z 29)/b
  | 3 => 2*supply z 0/(2*b)
  | 4 => 3*supply z 1/(2*b)
  | 5 => 4*supply z 2/(2*b)
  | 6 => 5*supply z 3/(2*b)
  | 7 => 6*supply z 4/(2*b)
  | 8 => 7*supply z 5/(2*b)
  | 9 => 1*supply z 6/(2*b)
  | _ => 0

variable {p : ArcId → ℝ} {z : ℕ → ℝ} {l b : ℝ}

theorem masses_nn (h : Flow p) (t : Middle.Input (col p) l b) (pos : 0 < b)
    (i : ℕ) : 0 ≤ masses (col p) b i := by
  have a0 : 0 ≤ 1-col p 2/b := sub_nonneg.mpr ((div_le_one pos).mpr t.upper)
  have a1 : 0 ≤ groups (col p) := by
    unfold groups
    linarith only [t.first.lossR,t.second.lossR]
  have a2 : 0 ≤ col p 2-col p 1-groups (col p)-mean (col p) 29 := by
    unfold groups mean
    linarith only [t.slack.1,t.slack.2]
  have y (n k : ℕ) (u : k < 7) : 0 ≤ n*supply (col p) k/(2*b) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (supply_nonneg h u)) (by positivity)
  unfold masses
  split
  · exact a0
  · exact div_nonneg a1 pos.le
  · exact div_nonneg a2 pos.le
  · simpa only [Nat.cast_ofNat,Nat.cast_one] using y 2 0 (by decide)
  · simpa only [Nat.cast_ofNat,Nat.cast_one] using y 3 1 (by decide)
  · simpa only [Nat.cast_ofNat,Nat.cast_one] using y 4 2 (by decide)
  · simpa only [Nat.cast_ofNat,Nat.cast_one] using y 5 3 (by decide)
  · simpa only [Nat.cast_ofNat,Nat.cast_one] using y 6 4 (by decide)
  · simpa only [Nat.cast_ofNat,Nat.cast_one] using y 7 5 (by decide)
  · simpa only [Nat.cast_ofNat,Nat.cast_one] using y 1 6 (by decide)
  · exact le_rfl

theorem masses_one (z : ℕ → ℝ) (pos : 0 < b) :
    ∑ i ∈ range 10, masses z b i = 1 := by
  norm_num [sum_range_succ,masses,mean,supply,dev,terms,Dual.amount]
  field_simp
  ring

theorem simplex (h : Flow p) (t : Middle.Input (col p) l b) (pos : 0 < b) :
    (∀ i, 0 ≤ masses (col p) b i) ∧ ∑ i ∈ range 10, masses (col p) b i = 1 :=
  ⟨masses_nn h t pos,masses_one _ pos⟩

end Scan

end
end HP3D.Profile.Compact
