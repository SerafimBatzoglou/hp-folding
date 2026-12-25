module

public import FccHP.TowerIrreducible

/-! Instantiate the exact field sizes and extension degrees in all graph coding stages. -/
@[expose] public section
namespace FccHP.Tower
open QuadraticAlgebra
variable {K : Type} [Field K] {c : K}

open Polynomial
noncomputable section

open Coding
variable {r : ℕ}

def depth (r i : ℕ) := Nat.log 2 (rate r i)

theorem rate_eq (big : Large r) (i : ℕ) : rate r i = 2^depth r i := by
  obtain ⟨t,_,e⟩ := big.at_level i
  rw [depth,e,Nat.log_pow (by decide : 1 < 2)]

theorem arity_eq (big : Large r) (i : ℕ) : arity r i = 2^(2^(depth r i+1)) := by
  rw [arity,pow_succ' 2 (depth r i),← rate_eq big i]

theorem width_eq (big : Large r) (i : ℕ) : width r (i+1) = 2^(depth r i*8) := by
  rw [width_succ,pow_mul,← rate_eq big i]

def fieldAt (r i : ℕ) := ground (depth r i+1)

def number (big : Large r) (i : ℕ) : Fin (arity r i) ≃ (fieldAt r i).F :=
  (finCongr (arity_eq big i)).trans (fieldAt r i).number

def stage (big : Large r) (i : ℕ) : Stage r i where
  K := (fieldAt r i).F
  number := number big i
  modulus := modulus (fieldAt r i).mark (depth r i*8)
  monic := (degree_info _ _).1
  irr := irreducible (fieldAt r i).valid _
  degree := (degree_info _ _).2.trans (width_eq big i).symm

theorem expansion (big : Large r) (h : ℕ) :
    Expansive (rules (stage big)) h := rules_expand (stage big) big h
end

end FccHP.Tower
