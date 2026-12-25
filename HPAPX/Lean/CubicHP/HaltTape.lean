module

public import CubicHP.WireDevice

/-! Extend a finite-support TM0 machine to its exact time bound by leaving the halting tape unchanged. -/
@[expose] public section
namespace CubicHP.Sim

open Turing NPComplete.CookLevin TM2to1
abbrev Symbol := Option Bool
abbrev Computer := TM0ComputableAux Bool
abbrev Config (M : Computer) := TM0.Cfg Symbol M.Λ
variable (M : Computer)

/-- Absorb a halted configuration rather than erasing its output. -/
def tick (c : Config M) := (TM0.step M.M c).getD c

theorem supported (c : Config M) (hc : c.q ∈ M.S) : (tick M c).q ∈ M.S := by
  obtain ⟨q,t⟩ := c
  change q ∈ M.S at hc
  cases e : M.M q t.head with
  | none => simpa [tick,TM0.step,e] using hc
  | some u =>
    obtain ⟨r,a⟩ := u
    have p : r ∈ M.S := @M.supports.2 q t.head r a e hc
    simpa [tick,TM0.step,e] using p

theorem agrees {c z : Config M} {n : ℕ} (h : StepsTo (TM0.step M.M) c z n) :
    (tick M)^[n] c = z := by
  induction n generalizing z with
  | zero => exact Option.some.inj h
  | succ n ih =>
    unfold StepsTo at h
    rw [Function.iterate_succ_apply'] at h
    cases e : ((fun a : Option (Config M) => a.bind (TM0.step M.M))^[n]) (some c) with
    | none => simp [e] at h
    | some b =>
      simp only [e,Option.bind_some] at h
      rw [Function.iterate_succ_apply',ih e,tick,h]
      rfl

theorem stopped {input output : List Symbol} {n : ℕ}
    (h : MachineOutputsInTime M.M input output n) :
    ((tick M)^[n] (TM0.init input)).Tape = Tape.mk₁ output := by
  obtain ⟨q,k,le,steps,stop⟩ := h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  have fixed : tick M ⟨q,Tape.mk₁ output⟩ = ⟨q,Tape.mk₁ output⟩ := by rw [tick,stop]; rfl
  rw [Nat.add_comm,Function.iterate_add_apply,agrees M steps,Function.iterate_fixed fixed]

end CubicHP.Sim
