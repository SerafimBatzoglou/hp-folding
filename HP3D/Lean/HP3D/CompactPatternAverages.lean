module

public import HP3D.CompactPatternShift

/-! The common group and isolated run coordinates are averages of the same fifteen deviations. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def routes (iso : Bool) : ℕ := if iso then 4 else 3

def mapEntry (iso : Bool) (a j : ℕ) : ℤ :=
  match a with
  | 0 => if j = 3 ∨ j = 4 then 1 else if iso ∧ (j = 5 ∨ j = 6) then -1 else 0
  | 1 => if j = 0 then 2 else if j = 3 ∨ j = 4 then -1 else 0
  | 2 => if j = 1 ∨ j = 2 then 1 else 0
  | 3 => if j = 5 ∨ j = 6 then 1 else 0
  | _ => 0

def mapping (iso : Bool) : Kernel := fun a j => (mapEntry iso a j:ℝ)/2

def direction (iso : Bool) (a j : ℕ) : ℤ :=
  match a with
  | 0 => if j = 0 ∨ j = 3 ∨ j = 4 ∨ (¬iso ∧ (j = 1 ∨ j = 2)) then 1 else 0
  | 1 => if j = 0 ∨ j = 7 ∨ j = 8 then 1 else 0
  | 2 => if iso ∧ (j = 1 ∨ j = 2) then 1 else 0
  | 3 => if j = 0 ∨ 3 ≤ j ∧ j ≤ 6 then 1 else 0
  | _ => 0

def basis (iso : Bool) : Kernel := fun a j => direction iso a j

def followed (z : ℕ → ℝ) := (z 61+z 347)/2
def isolated (z : ℕ → ℝ) := (z 42-z 52+(z 328-z 338))/2
def lost (z : ℕ → ℝ) := (Merge.loss z 0+Merge.loss z 286)/2

def rates (iso : Bool) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => followed z - if iso then isolated z else 0
  | 1 => z 4-followed z
  | 2 => lost z
  | 3 => isolated z
  | _ => 0

theorem rates_eq (iso : Bool) (z : ℕ → ℝ) :
    average (mapping iso) (dev z) = rates iso z := by
  funext a
  match a with
  | 0 | 1 | 2 | 3 | _+4 =>
    cases iso <;> norm_num [average,mapping,mapEntry,contract,sum_range_succ,dev,terms,
      Dual.amount,rates,followed,lost,Merge.loss,isolated] <;> ring

theorem limits {z : ℕ → ℝ} {l b : ℝ} (t : Middle.Input z l b) :
    0 ≤ isolated z ∧ isolated z ≤ followed z ∧ followed z ≤ z 4 ∧
    0 ≤ lost z ∧ lost z ≤ z 4 := by
  unfold isolated followed lost
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [t.left.fourth,t.right.fourth,t.pos 127,t.pos 413]
  · linarith only [t.left.third,t.right.third,t.pos 126,t.pos 412]
  · linarith only [t.first.uv,t.second.uv]
  · linarith only [t.first.loss0,t.second.loss0]
  · linarith only [t.first.lossV,t.second.lossV]

end Pattern
end
end HP3D.Profile.Compact
