module

public import FccHP.ProtectNearest

/-! Account for all q squared positions. Fewer than one in 32 corrupt
bits imply fewer than q/8 field errors after nearest decoding. -/
@[expose] public section
namespace FccHP.Protect
variable {b t : ℕ}

theorem distance_sum {α β : Type} [Fintype α] [DecidableEq β] (f g : α → β) :
    hammingDist f g = ∑ i, if f i ≠ g i then 1 else 0 := by
  rw [hammingDist,Finset.sum_boole,Nat.cast_id]

theorem blocks (s : Stream b) (r : Binary b) :
    hammingDist (concat s) r = ∑ x, hammingDist (inner (s x)) (block r x) := by
  simp only [distance_sum]
  rw [← Fintype.sum_prod_type' (fun x i => if inner (s x) i ≠ block r x i then 1 else (0:ℕ))]
  symm
  apply Fintype.sum_equiv finProdFinEquiv
  rintro ⟨x,i⟩
  simp only [concat_apply,block]
  rfl

theorem loss (s : Stream b) (r : Binary b) :
    2^b*hammingDist s (read r) ≤ 4*hammingDist (concat s) r := by
  rw [blocks,distance_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split
  · rw [Nat.mul_one]
    exact error_cost (by assumption)
  simp

theorem radius {s : Stream b} {r : Binary b}
    (few : 32*hammingDist (concat s) r < 2^b*2^b) : 8*hammingDist s (read r) < 2^b := by
  have t := Nat.mul_le_mul_left 8 (loss s r)
  rw [mul_left_comm,← Nat.mul_assoc 8 4] at t
  exact Nat.lt_of_mul_lt_mul_left (t.trans_lt few)

theorem read_bound {s : Stream b} {r : Binary b}
    (few : 32*hammingDist (concat s) r < 2^b*2^b) :
    hammingDist s (read r) ≤ 2^b/8 := by
  have := radius few
  omega

end FccHP.Protect
