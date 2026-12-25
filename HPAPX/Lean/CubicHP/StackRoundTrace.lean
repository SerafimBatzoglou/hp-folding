module

public import CubicHP.StackRoundMachines

/-! The sequence of exact assignments visited by reverse decoding, with changing variable counts. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open Amplify
variable {L C : ℕ} (A : Amplifier L C) (p : Problem)

theorem trace (n : ℕ) (z : (A.run p n).out.State) :
    ∃ y : ∀ i, (A.run p i).out.State, y n = z ∧
      y 0 = (A.run p n).back z ∧
      ∀ i, i < n → y i = (A.step (A.run p i).out).back (y (i+1)) := by
  induction n with
  | zero => exact ⟨fun i => if e : i = 0 then e.symm ▸ z else fun _ => 0,
      by simp,by simp [Amplifier.run]; rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨y,last,first,step⟩ := ih ((A.step (A.run p n).out).back z)
    refine ⟨Function.update y (n+1) z,Function.update_self ..,?_,?_⟩
    · rw [Function.update_of_ne (by omega : 0 ≠ n+1)]
      exact first
    intro i hi
    rw [Function.update_of_ne (by omega : i ≠ n+1)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · rw [Function.update_self]
      exact last
    · rw [Function.update_of_ne (by omega : i+1 ≠ n+1)]
      exact step i lt

end CubicHP.Machine.Stack.Rounds
