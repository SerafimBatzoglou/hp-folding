module

public import CubicHP.StackReverseFold

/-! Every reached system and assignment fits a common polynomial envelope, including round zero. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open Amplify Amplifier
variable {L C : ℕ} (A : Amplifier L C)

def cap (C : ℕ) (p : Problem) := p.vars + (2*p.rows)^C * p.rows

theorem sizes (p : Problem) {i : ℕ} (hi : i ≤ rounds p) :
    (A.run p i).out.vars ≤ cap C p ∧ (A.run p i).out.rows ≤ cap C p := by
  have cp : 0 < C := Nat.pos_of_ne_zero (fun e => by
    have a := (A.step p).out.pos.trans_le (A.growth p)
    rw [e,Nat.zero_mul] at a
    exact (Nat.lt_irrefl _ a))
  have pow := (Nat.pow_le_pow_right cp hi).trans (polynomial p C)
  have le := (Nat.mul_le_mul_right p.rows pow).trans (Nat.le_add_left _ p.vars)
  refine ⟨?_,(A.count p i).trans le⟩
  cases i with
  | zero => exact Nat.le_add_right ..
  | succ i => exact (A.bound p i).trans le

variable {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem}

theorem capacity (C : ℕ) (h : Supplies k x p) : Count k x (fun u => cap C (p u)) :=
  h.vars.add ((((Count.const k x 2).mul h.rows).pow C).mul h.rows)

theorem forward_size {n : U → ℕ} (h : Supplies k x p) (bound : ∀ u, n u ≤ rounds (p u)) :
    RangeBound k x n (fun u i => problemBits (A.run (p u) i).out) := by
  intro r
  obtain ⟨P,b⟩ := (capacity C h).room.bound r
  refine ⟨P,fun u key i hi => ?_⟩
  obtain ⟨v,t⟩ := sizes A (p u) (hi.trans (bound u))
  exact (problem_size _ v t).trans (b u key)

theorem backward_size {n : U → ℕ} (h : Supplies k x p)
    (bound : ∀ u, n u ≤ rounds (p u)) (y : ∀ u i, (A.run (p u) i).out.State) :
    RangeBound k x n (fun u i => binary (List.ofFn (y u i))) := by
  intro r
  obtain ⟨P,b⟩ := (capacity C h).bound r
  refine ⟨P,fun u key i hi => ?_⟩
  rw [binary_length,List.length_ofFn]
  exact (sizes A (p u) (hi.trans (bound u))).1.trans (b u key)

end CubicHP.Machine.Stack.Rounds
