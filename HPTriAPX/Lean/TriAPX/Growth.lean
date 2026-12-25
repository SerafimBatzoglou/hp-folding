module
public import TriAPX.Suffix

/-! A two-term invariant pays for all bad suffixes. There are at
least q/2 good extensions per good prefix on average. -/
@[expose] public section
namespace TriAPX.Code
open Finset

def potential (n : ℕ) := ∑ a ∈ range n, (good a).card * (2^242)^(n-a)

theorem recurrence (n : ℕ) :
    (good n).card * q ≤ (good (n+1)).card + potential (n+1) := by
  refine (extension_size n).trans ((card_le_card (extension_cover n)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _)))
  refine card_biUnion_le.trans ?_
  exact sum_le_sum fun a _ => loss_bound a _

theorem potential_step (n : ℕ) :
    potential (n+1) = (potential n + (good n).card) * 2^242 := by
  rw [potential,potential,sum_range_succ,Nat.add_mul,sum_mul]
  congr 1
  · apply sum_congr rfl
    intro a ha
    have := mem_range.mp ha
    rw [show n+1-a = n-a+1 by omega,Nat.pow_succ,Nat.mul_assoc]
  rw [show n+1-n = 1 by omega,Nat.pow_one]

theorem advance (n : ℕ) (h : potential n ≤ (good n).card) :
    potential (n+1) ≤ (good (n+1)).card ∧
    (good n).card * 2^255 ≤ (good (n+1)).card := by
  have split : 2^255 + 2^255 = q := by decide +kernel
  have small : 2^242 + 2^242 ≤ (2^255 : ℕ) := by decide +kernel
  have up : potential (n+1) ≤ (good n).card * 2^255 := by
    rw [potential_step]
    apply (Nat.mul_le_mul_right _ (Nat.add_le_add_right h (good n).card)).trans
    rw [Nat.add_mul,←Nat.mul_add]
    exact Nat.mul_le_mul_left _ small
  have t := recurrence n
  rw [← split,Nat.mul_add] at t
  have grow := Nat.le_of_add_le_add_right (t.trans (Nat.add_le_add_left up _))
  exact ⟨up.trans grow,grow⟩

theorem grow (n : ℕ) : potential n ≤ (good n).card ∧
    (good n).card * 2^255 ≤ (good (n+1)).card := by
  suffices h : potential n ≤ (good n).card from ⟨h,(advance n h).2⟩
  induction n with
  | zero => simp [potential]
  | succ n ih => exact (advance n ih).1

theorem available_tile (n : ℕ) : (good n).Nonempty := by
  induction n with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,good_iff.mpr ?_⟩
    intro a b c ab bc cn
    omega
  | succ n ih =>
    exact card_pos.mp (lt_of_lt_of_le (Nat.mul_pos (card_pos.mpr ih)
      (Nat.pow_pos (by decide))) (grow n).2)

theorem exists_sync (n : ℕ) : ∃ x : Tile n, Sync (read x) n := by
  obtain ⟨x,hx⟩ := available_tile n
  exact ⟨x,good_iff.mp hx⟩

end TriAPX.Code
