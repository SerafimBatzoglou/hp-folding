module

public import CubicHP.StackTape

/-! Track the first halting instant, tape length and exact unpadded result. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Simulate

open NPComplete.CookLevin Sim
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_cons_inv)
variable {M : Computer} {x y : Tape}

namespace Row
variable (c : Row M)

def atTime (i : ℕ) := next^[i] c

@[simp] theorem zero : c.atTime 0 = c := rfl
theorem succ (i : ℕ) : c.atTime (i+1) = (c.atTime i).next := Function.iterate_succ_apply' _ _ _
theorem shift (i : ℕ) : c.atTime (i+1) = c.next.atTime i := Function.iterate_succ_apply _ _ _

theorem bounded (i : ℕ) : (c.atTime i).size ≤ c.size+i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [succ]
    exact (c.atTime i).next_size.trans (Nat.add_le_add_right ih _)

theorem canonical (h : c.clean) (i : ℕ) : (c.atTime i).clean := by
  induction i with
  | zero => exact h
  | succ i ih => rw [succ]; exact next_clean _ ih

theorem follows {t : ℕ} {z : Config M}
    (h : StepsTo (Turing.TM0.step M.M) c.config z t) :
    (c.atTime t).config = z ∧ ∀ i, i < t → (c.atTime i).cmd ≠ none := by
  induction t generalizing c with
  | zero => exact ⟨Option.some.inj h,fun i hi => by omega⟩
  | succ t ih =>
    obtain ⟨a,step,rest⟩ := stepsTo_cons_inv _ h
    have e : c.next.config = a := by rw [next_spec,Sim.tick,step]; rfl
    rw [← e] at rest
    obtain ⟨stop,live⟩ := ih _ rest
    refine ⟨by rw [shift,stop],?_⟩
    rintro (_|i) hi
    · intro hn
      rw [zero] at hn
      have he := order_spec c.q c.r.headI
      change c.cmd.map _ = _ at he
      rw [hn] at he
      have st : Turing.TM0.step M.M c.config = none := by
        rw [step_eq_none_iff]
        simp only [config,Turing.Tape.mk'_head,Turing.ListBlank.head_mk]
        exact he.symm
      rw [st] at step
      contradiction
    · rw [shift]
      exact live i (by omega)

end Row

theorem simulation {t : ℕ} (h : MachineOutputsInTime M.M (tapeSymbols x) (tapeSymbols y) t) :
    ∃ n, n ≤ t ∧ (∀ i, i < n → ((input M x).atTime i).cmd ≠ none) ∧
      ((input M x).atTime n).cmd = none ∧ ((input M x).atTime n).r = tapeSymbols y := by
  obtain ⟨q,n,le,steps,stop⟩ := h
  obtain ⟨e,g⟩ := (input M x).follows steps
  have clean : (input M x).clean := ⟨clean_nil,clean_input x⟩
  refine ⟨n,le,g,Row.stop _ (e.symm ▸ stop),?_⟩
  apply Clean.unique ((input M x).canonical clean n).2 (clean_input y)
  have w := congrArg (fun c : Config M => c.Tape.right₀) e
  simpa only [Row.config,Turing.Tape.mk₁,Turing.Tape.mk₂,Turing.Tape.mk'_right₀] using w

end CubicHP.Machine.Stack.Simulate
