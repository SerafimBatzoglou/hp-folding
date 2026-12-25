module

public import HP3D.ReturnTable

/-! The largest permitted payment increases with each clearance and is uniformly bounded by a constant times the size of the join. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


theorem toNat_le {a b : Bool} (h : a ≤ b) : a.toNat ≤ b.toNat := by
  revert h
  cases a <;> cases b <;> decide

variable {i j i' j' : Side}

theorem short_mono (k : ℕ) (plus hh : Bool) (a : i ≤ i') (b : j ≤ j') :
    short k plus hh i j ≤ short k plus hh i' j' := by
  have ai : i.1 ≤ i'.1 := a.1
  have bj : j.1 ≤ j'.1 := b.1
  have ax := toNat_le a.2
  have by' := toNat_le b.2
  cases plus <;> simp only [short,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_false,ite_true] <;> split_ifs <;> omega

theorem event_mono (a : i ≤ i') (b : j ≤ j') (h : event i j = true) :
    event i' j' = true := by
  have ai : i.1 ≤ i'.1 := a.1
  have bj : j.1 ≤ j'.1 := b.1
  simp only [event,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  omega

theorem back_mono (k : ℕ) (a : i ≤ i') : back k i ≤ back k i' := by
  have ai : i.1 ≤ i'.1 := a.1
  have ax := toNat_le a.2
  unfold back
  split_ifs <;> omega

theorem front_mono (k : ℕ) (b : j ≤ j') : front k j ≤ front k j' := by
  have bj : j.1 ≤ j'.1 := b.1
  have by' := toNat_le b.2
  unfold front
  split_ifs <;> omega

theorem tube_mono (k : ℕ) (a : i ≤ i') (b : j ≤ j') : tube k i j ≤ tube k i' j' := by
  unfold tube
  split
  · rename_i h
    rw [ite_eq_left ⟨h.1,event_mono a b h.2⟩]
  exact Nat.zero_le _

theorem pay_mono (k : ℕ) (plus hh : Bool) (a : i ≤ i') (b : j ≤ j') :
    pay k plus hh i j ≤ pay k plus hh i' j' := by
  unfold pay
  split
  · exact short_mono k plus hh a b
  exact max_le_max (max_le_max (short_mono k plus hh a b) (tube_mono k a b))
    (max_le_max (back_mono k a) (front_mono k b))

theorem pay_bound (k : ℕ) (plus hh : Bool) (i j : Side) : pay k plus hh i j ≤ 4*k := by
  by_cases z : k = 0
  · simp [z,pay,short]
  have s := short_bound k plus hh i j
  unfold pay
  split
  · omega
  simp only [max_le_iff]
  refine ⟨⟨by omega,?_⟩,?_,?_⟩
  · unfold tube; split <;> omega
  · have := bit i.2; unfold back; split_ifs <;> omega
  have := bit j.2; unfold front; split_ifs <;> omega

end HP3D.Profile.Runs.Returns
