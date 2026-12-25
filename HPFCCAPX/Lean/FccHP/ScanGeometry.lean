module

public import FccHP.ScanTable

/-! Natural-number equality tests for collisions and contact directions. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data} {i j k : ℕ}

def same (c : Counts) := c 0 = c 1 ∧ c 2 = c 3 ∧ c 4 = c 5

def apart (x y : ℕ) := x+1 = y ∨ y+1 = x

def close (c : Counts) :=
  (c 0 = c 1 ∧ apart (c 2) (c 3) ∧ apart (c 4) (c 5)) ∨
  (c 2 = c 3 ∧ apart (c 0) (c 1) ∧ apart (c 4) (c 5)) ∨
  (c 4 = c 5 ∧ apart (c 0) (c 1) ∧ apart (c 2) (c 3))

instance (c : Counts) : Decidable (same c) := by unfold same; infer_instance

instance (c : Counts) : Decidable (close c) := by unfold close apart; infer_instance

theorem same_eq (c : Counts) : same c ↔ site c = 0 := by
  simp [same,site,Prod.mk_eq_zero,sub_eq_zero]

theorem apart_eq (x y : ℕ) : apart x y ↔ (x:ℤ)-y = 1 ∨ (x:ℤ)-y = -1 := by
  unfold apart
  omega

theorem close_eq (c : Counts) : close c ↔ site c ∈ dirs := by
  have hz (x y : ℕ) : x = y ↔ (x:ℤ)-y = 0 := by omega
  simp only [close,apart_eq,hz]
  simp only [site,dirs,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  clear hz
  constructor <;> intro h <;> grind (splits := 18) only

end FccHP.Scan
