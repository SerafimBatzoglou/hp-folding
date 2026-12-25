module

public import HP3D.RunLayouts

/-! Asymmetric clearances for a positive return. The marked bit is the triple at the near row in the orientation used by this join. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


abbrev Side := ℕ × Bool

def short (k : ℕ) (plus hh : Bool) (i j : Side) :=
  if k = 0 then 0 else
  let s := if plus then j else i
  if s.1 = 0 then 0 else
  if !hh then min k 2 else
  if !plus then 3 + i.2.toNat else
  if k < 4 then 2 + j.2.toNat else 2

def event (i j : Side) : Bool :=
  decide (2 ≤ i.1) || (decide (1 ≤ i.1) && decide (3 ≤ j.1)) || decide (4 ≤ j.1)

def back (k : ℕ) (i : Side) :=
  if 2 ≤ i.1 then 4 + i.2.toNat + (if 8 ≤ i.1 then (k-5)/2 else 0) else 0

def front (k : ℕ) (j : Side) :=
  if 4 ≤ j.1 then 6 + j.2.toNat + (if 6 ≤ j.1 then (k-5)/2 else 0) else 0

def tube (k : ℕ) (i j : Side) :=
  if 13 ≤ k ∧ event i j = true then (k-3)/2 else 0

def pay (k : ℕ) (plus hh : Bool) (i j : Side) :=
  if k < 4 then short k plus hh i j else
  max (max (short k plus hh i j) (tube k i j)) (max (back k i) (front k j))

theorem bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem short_bound (k : ℕ) (plus hh : Bool) (i j : Side) :
    short k plus hh i j ≤ 4 := by
  have := bit i.2
  have := bit j.2
  simp only [short]
  split_ifs <;> omega

theorem back_step (k : ℕ) (hk : 17 ≤ k) (i : Side) :
    back k i + 1 ≤ max ((k+2-3)/2) (back (k+2) i) := by
  have := bit i.2
  unfold back
  split_ifs <;> omega

theorem front_step (k : ℕ) (hk : 17 ≤ k) (j : Side) :
    front k j + 1 ≤ max ((k+2-3)/2) (front (k+2) j) := by
  have := bit j.2
  unfold front
  split_ifs <;> omega

theorem pay_step (k : ℕ) (hk : 17 ≤ k) (plus hh : Bool) (i j : Side) :
    pay k plus hh i j + (event i j).toNat ≤ pay (k+2) plus hh i j := by
  simp only [pay,ite_eq_right (show ¬ k < 4 by omega),
    ite_eq_right (show ¬ k+2 < 4 by omega),tube,show 13 ≤ k by omega,
    show 13 ≤ k+2 by omega,true_and]
  cases e : event i j with
  | true =>
    have a := short_bound k plus hh i j
    have b := back_step k hk i
    have c := front_step k hk j
    simp only [ite_true,Bool.toNat_true]
    omega
  | false =>
    have a : ¬2 ≤ i.1 := fun h => by simp [event,h] at e
    have b : ¬4 ≤ j.1 := fun h => by simp [event,h] at e
    simp [back,front,a,b,short,show k ≠ 0 by omega,show ¬k < 4 by omega,
      show ¬k+2 < 4 by omega,min_eq_right (show 2 ≤ k by omega)]

end HP3D.Profile.Runs.Returns
