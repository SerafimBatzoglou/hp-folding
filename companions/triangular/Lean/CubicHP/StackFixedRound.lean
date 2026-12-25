module

public import CubicHP.StackRoundPorts

/-! Only the normalized local lookup remains for all rounds of the actual amplifier. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open Amplify Normalize

theorem fixed_size : Dimensions fixed := by
  intro U x p h
  exact padded h (D := Mix.degree) (by decide +kernel)

theorem fixed_vote : Voting fixed := by
  intro U x p y h a
  exact Positions.recover (p := p) (n := fun u => width Mix.degree (p u))
    (fun _ => Nat.le_pow_clog (by decide +kernel) _) y h a

theorem fixed_step (port : Local fixed) : Machines amplifier.step :=
  of_local fixed_size port fixed_vote

theorem all_rounds (port : Local fixed) : Machines amplifier.amplify :=
  iterate (fixed_step port)

end CubicHP.Machine.Stack.Rounds
