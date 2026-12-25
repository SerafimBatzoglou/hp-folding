module

public import CubicHP.StackMixedPorts

/-! Polynomial-time construction and total assignment decoding of the actual deterministic amplifier. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open Amplify Normalize

theorem lookup : Local fixed := by
  intro U x p h
  exact Sockets.normalized h

theorem step : Machines amplifier.step := fixed_step lookup

theorem complete : Machines amplifier.amplify := all_rounds lookup

theorem generate : Poly problemBits problemBits (fun p => (amplifier.amplify p).out) :=
  complete.forward

theorem recover : Poly (encode amplifier.amplify) binary (decode amplifier.amplify) :=
  complete.backward

theorem amplification :
    Machines amplifier.amplify ∧
      ∀ p : Problem, p.Sat → (amplifier.amplify p).out.Sat ∧
        ∀ y, threshold * (amplifier.amplify p).out.errors y < (amplifier.amplify p).out.rows →
          p.accepts ((amplifier.amplify p).back y) :=
  ⟨complete,CircuitTransfer.recovery⟩

end CubicHP.Machine.Stack.Rounds
