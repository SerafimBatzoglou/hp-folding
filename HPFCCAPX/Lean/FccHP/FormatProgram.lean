module

public import FccHP.FormatSource

/-! Total reduction and solution maps on strings. No proof of the baseline ratio is supplied to either map. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

variable {b : ℕ} (h : 2 ≤ b) {R : ℚ} (r : 1 < R)

namespace Source
variable (s : Source)

def target : Word := s.val.obj.word s.val.mode s.val.baseline s.property.2 h r

def recover (a : Data) : Data :=
  match get (StepCode.size (s.target h r)) a with
  | none => List.ofFn s.val.baseline
  | some f => List.ofFn (s.val.obj.solve s.val.mode s.val.baseline s.property.2 h r f)

theorem recover_length (a : Data) : (s.recover h r a).length = s.val.t := by
  unfold recover
  split <;> exact List.length_ofFn

end Source

def instanceMap (u : Data) : Data :=
  match validate u with
  | some s => letters (s.target h r)
  | none => []

def solutionMap (u a : Data) : Data :=
  match validate u with
  | some s => s.recover h r a
  | none => []

def cap (n : ℕ) := Objective.coefficient b h R * n^degree (Compare.target 16)

theorem limits_of (s : Source) :
    (s.target h r).length ≤ cap (R := R) h s.val.pack.length := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.val.lengths.1 _))
  refine le_trans ?_ (monomial _ _ _ _ _ _)
  let D := (s.val.obj.presents s.val.mode s.val.baseline s.property.2).plan r
    (count b (level b h R))
  change D.program.1.length ≤ _
  unfold Problem.Plan.program
  split
  · exact le_max_left _ _
  exact (Verifier.verified D.C (count_pos _ _) (fun _ => s.property.1)
    le_rfl (level b h R)).1.trans (le_max_right _ _)

theorem sizes (u a : Data) :
    (instanceMap h r u).length ≤ cap (R := R) h u.length ∧
    (solutionMap h r u a).length ≤ u.length := by
  unfold instanceMap solutionMap
  cases e : validate u with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some s =>
    rw [(validate_iff u s).mp e]
    change (letters _).length ≤ _ ∧ (s.recover h r a).length ≤ _
    rw [letters_length,Source.recover_length]
    exact ⟨limits_of h r s,le_trans (by omega) s.val.lengths.1⟩

end FccHP.Format
