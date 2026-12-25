module

public import CubicHP.StackTowerEncodingStep

/-! Iterate the coordinate proof through both towers and arbitrary proof casts. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open Tower QuadraticAlgebra
open scoped Tower.Chart
variable {F : Type} [Field F] {n d : ℕ} {T : Chart F n} {enc : F → Tape}

theorem castLaw {m : ℕ} (h : n = m) (e : Encodes d T.x (pack T enc)) :
    Encodes d (h ▸ T : Chart F m).x (pack (h ▸ T : Chart F m) enc) := by
  subst m
  exact e

variable [DecidableEq F] [CharP F 2] {c : F}

theorem start_eq (h : Good c) (a : F) : pack (Tower.start h) enc a = enc a := by
  simp only [pack,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

theorem towerLaw (h : Good c) (e : Encodes d c enc) (j : ℕ) :
    Encodes (d+j) (Chart.tower h j).x (pack (Chart.tower h j) enc) := by
  induction j with
  | zero =>
    rw [Chart.tower,show pack (Tower.start h) enc = enc from funext (start_eq h)]
    exact e
  | succ j ih =>
    rw [Chart.tower]
    exact castLaw _ (doubleLaw (Nat.two_pow_pos _) ih)

def groundBits (i : ℕ) := pack (ground i) basic

theorem ground_law (i : ℕ) : Encodes i (ground i).x (groundBits i) := by
  have h := towerLaw Tower.base baseLaw i
  rw [Nat.zero_add] at h
  exact h

abbrev extChart (i j : ℕ) := Chart.tower (ground i).ok j
def extBits (i j : ℕ) := pack (extChart i j) (groundBits i)

theorem extension_law (i j : ℕ) :
    Encodes (i+j) (extChart i j).x (extBits i j) :=
  towerLaw (ground i).ok (ground_law i) j

end CubicHP.Machine.Stack.BinaryTower
