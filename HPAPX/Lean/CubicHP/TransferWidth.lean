module

public import CubicHP.BitTransfer
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Explicit size bound from the number of gates through the graph union to the word. -/
@[expose] public section
namespace CubicHP.TransferSize

open Amplify BinarySource
variable {C R J n : ℕ} (A : Amplifier R C) (c : Fin J → Circuit (bits n))

def count (l : ℕ) :=
  let m := l*Constraint.factor 3
  let k := m + m*3*(Mix.degree*Mix.degree)*2
  Patch.count (Clause.triples k) (Clause.size k) 27
def multiplier := 603 * 40 * (1 + 6*(Mix.degree*Mix.degree))

theorem count_eq (l : ℕ) : count l = multiplier * l := by
  unfold count multiplier Clause.triples Clause.size Patch.count Constraint.factor
  ring

def partSize (i : Fin J) := count (encodedAt A c i).out.rows

theorem positive (i : Fin J) : 0 < partSize A c i := by
  rw [partSize,count_eq]
  exact Nat.mul_pos (by unfold multiplier; positivity) (encodedAt A c i).out.pos

def perPart (C g : ℕ) := multiplier * ((2*(g+1))^C * (g+1))

theorem part_limit (g : ℕ) (bound : ∀ i, (c i).gates ≤ g) (i : Fin J) :
    partSize A c i ≤ perPart C g := by
  rw [partSize,count_eq,perPart]
  apply Nat.mul_le_mul_left
  apply (A.row_bound (instanceAt c i)).trans
  have h : (instanceAt c i).rows ≤ g+1 := by
    rw [instanceAt,(c i).counts.1]
    exact Nat.add_le_add_right (bound i) _
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _) h

def components (C r J g : ℕ) := 4*(2^(2*r)+J*perPart C g)*(r^100)^J

theorem union_limit (r g : ℕ) (bound : ∀ i, (c i).gates ≤ g) :
    4*Threshold.base r (partSize A c)*(r^100)^J ≤ components C r J g := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => part_limit A c g bound i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))

def budget (C r J g : ℕ) :=
  let N := components C r J g
  1 + 6*N*Spell.perStrand N (K (r^4)*(2^(2*r)+6*N))

theorem width (g : ℕ) (bound : ∀ i, (c i).gates ≤ g) :
    (Amplify.word A c).length ≤ budget C (Threshold.parameter (Q R) 36 J) J g := by
  refine (Threshold.length_bound (s := partSize A c) (parts A c) (Tower.labels (Q R) J)
    (Threshold.ready _ _ _).big (positive A c)).trans ?_
  have h := union_limit A c (Threshold.parameter (Q R) 36 J) g bound
  have bw := Nat.mul_le_mul_left (K ((Threshold.parameter (Q R) 36 J)^4))
    (Nat.add_le_add_left (Nat.mul_le_mul_left 6 h) (2^(2*Threshold.parameter (Q R) 36 J)))
  refine Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 6 h) ?_) 1
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left 78 (Nat.add_le_add_right bw 1))
    (Nat.mul_le_mul_left 10000 (Nat.add_le_add_right (Nat.add_le_add h bw) 10))) 1

end CubicHP.TransferSize
