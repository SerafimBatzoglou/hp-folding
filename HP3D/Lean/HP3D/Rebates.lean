module

public import HP3D.Cancellations

/-! A local equality exposes the remaining five or nine ordered
units at an even streak end and the unused adjacency allowance
at an isolated canceled long pair. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide

def deduction (c : Prop) (u : Bool) : ℝ := if c then 9+5*unitR u else 0
def balance (b d u : Bool) (c p : Prop) : ℝ :=
  if b ∧ ¬d then
    if c then (if u then 0 else 9) else if p then 9-4*unitR u else 0
  else 0

theorem balance_nonneg (b d u : Bool) (c p : Prop) : 0 ≤ balance b d u c p := by
  cases u <;> unfold balance <;> split_ifs <;> norm_num [unitR]

theorem local_eq (b d u : Bool) (c p q : Prop)
    (h : q ↔ (b = true ∧ ¬c) ∧ ¬p) (l : c → b = true ∧ ¬p) (v : u → d = false) :
    (if q then (18:ℝ) else 0) - (if q ∧ u = true then 4 else 0) +
      (if p ∧ b = true then 9 else 0) + deduction c u + balance b d u c p =
    quote b d u + (if q ∧ d = true then 9 else 0) := by
  by_cases e : c <;> by_cases f : p <;> cases b <;> cases d <;> cases u <;>
    simp [balance,deduction,quote,unitR,h,e,f] at l v ⊢ <;> norm_num

namespace Release
variable {s : Slide} {a : Gaps} {r k : ℕ} {x : ℤ} {i : Ix}

def removed (h : r+s.len ≤ a.length) (i : Ix) :=
  ¬s.band i.2 ∨ lost h i.1 i.2

def singly (h : r+s.len ≤ a.length) (i : Ix) :=
  s.interior i ∧ lost h i.1 i.2 ∧ s.lookup oneNext a r i.1 i.2

def cost (h : r+s.len ≤ a.length) (i : Ix) :=
  (if removed h i then (18:ℝ) else 0) - (if singly h i then 4 else 0)

def debt (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) : ℝ :=
  if lost h k x ∧ s.blocked a r k (later k x) then 9 else 0

def rebate (h : r+s.len ≤ a.length) (i : Ix) :=
  if s.interior i then deduction (cancel h i.1 i.2) (s.lookup oneNext a r i.1 i.2) +
    balance (s.blocked a r i.1 i.2) (s.blocked a r i.1 (later i.1 i.2))
      (s.lookup oneNext a r i.1 i.2) (cancel h i.1 i.2) (lost h i.1 (earlier i.1 i.2))
  else 0

variable (h : r+s.len ≤ a.length)

theorem rebate_nonneg (i : Ix) : 0 ≤ rebate h i := by
  unfold rebate
  split
  · apply add_nonneg _ (balance_nonneg ..)
    unfold deduction unitR
    split_ifs <;> norm_num
  exact le_rfl

theorem debt_bounds (k : ℕ) (x : ℤ) : 0 ≤ debt h k x ∧ debt h k x ≤ 9 := by
  unfold debt; split <;> norm_num

theorem paid (i : Ix) :
    cost h i + debt h i.1 (earlier i.1 i.2) + rebate h i ≤ s.pay a r i + debt h i.1 i.2 := by
  by_cases v : s.interior i
  · have k := (index_ok v).1
    have g := inner_ok v
    have z := recurrence h k g
    rw [cancelled_iff h (active_ok v) g.1] at z
    have e := local_eq _ _ _ _ _ _ z (at_head h k) (clear_next h k g)
    simp only [cost,removed,singly,pay,rebate,debt,v,g.1,not_true_eq_false,
      false_or,true_and,ite_true,show later i.1 (earlier i.1 i.2) = i.2 by
        simp [later,earlier]]
    linarith only [e]
  rw [rebate,ite_eq_right v,pay,ite_eq_right v]
  have d : cost h i ≤ 18 := by unfold cost; split_ifs <;> norm_num
  linarith only [d,(debt_bounds h i.1 (earlier i.1 i.2)).2,(debt_bounds h i.1 i.2).1]

theorem total_paid :
    (∑ i ∈ s.grid, cost h i) + (∑ i ∈ s.grid, rebate h i) ≤
      (∑ i ∈ s.grid, s.pay a r i) + 18*s.N := by
  have e := sum_le_sum (s:=s.grid) fun i _ => paid h i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at e
  have v := sum_le_sum (s:=range (2*s.N)) fun k _ =>
    ends (debt h k) k s.w (debt_bounds h k)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at v
  push_cast at v
  simp only [grid,sum_product] at e ⊢
  linarith only [e,v]

end Release
end
end HP3D.Lower.Patch
