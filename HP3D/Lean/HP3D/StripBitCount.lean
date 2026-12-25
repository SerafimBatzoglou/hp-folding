module

public import HP3D.StripCatalog

/-! A bounded count of set bits, for lower bounds on simultaneous contacts. Excess bits may be ignored but a bit cannot be counted twice. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def countBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => if m=0 then 0 else 1+countBits n (m &&& (m-1))

def support (m : ℕ) := (range m).filter (fun i => m.testBit i)

variable {i m n : ℕ}

theorem in_support : i ∈ support m ↔ m.testBit i = true := by
  rw [support,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h),h⟩⟩

theorem count_bound (n m : ℕ) : countBits n m ≤ (support m).card := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [countBits]
    split
    · exact Nat.zero_le _
    next h =>
      have p : support (m &&& (m-1)) ⊂ support m := by
        constructor
        · intro i e
          rw [in_support,Nat.testBit_and,Bool.and_eq_true] at e
          exact in_support.mpr e.1
        intro a
        have b : m ≤ m-1 := by
          apply Nat.le_of_testBit
          intro i e
          have j := in_support.mp (a (in_support.mpr e))
          rw [Nat.testBit_and,Bool.and_eq_true] at j
          exact j.2
        omega
      have := card_lt_card p
      specialize ih (m &&& (m-1))
      omega

theorem pop_example : countBits 32 0x400000030000000000000000000000000000f0000000 = 7 := by
  decide +kernel

end Detour

end HP3D.Profile.Runs.Strip
