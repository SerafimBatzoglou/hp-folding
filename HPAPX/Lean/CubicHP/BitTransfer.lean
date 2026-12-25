module

public import CubicHP.HPInstance

/-! Binary-string instance and solution functions for the circuit transfer. -/
@[expose] public section
namespace CubicHP.Direction

open Amplify Threshold BinarySource Ratios

def hp (s : Candidate) := instanceOf (word s)

variable {J n : ℕ} (c : Fin J → Circuit (BinarySource.bits n))

def target := bits (CircuitTransfer.target c)
def solution (I : Instance Candidate) (y : Candidate) :=
  match decode (CircuitTransfer.target c) y with
  | none => I.seed
  | some f => CircuitTransfer.solution c I f

/-- Both the target instance and the solution map now use only binary strings.
    The score comparison is the generic one for source and target. -/
theorem guarantee (B : ℕ) (pb : 0 < B) :
    let g := ratioIso (Q threshold) 36 pb
    ∀ x : Factor,
    let v := precision B x
    let J := tests B v
    ∀ (I : Instance Candidate) (n : ℕ) (program : Fin J → Circuit (BinarySource.bits n)),
      I.ratio B 1 I.seed →
      Bounded I n →
      Represents program I (v+1) v →
      (∀ y, I.feasible (solution program I y) = true) ∧
      (∀ y, meets (hp (target program)) (g x) y → meets I x (solution program I y)) := by
  intro g x v J I n program seed bound correct
  have h := CircuitTransfer.guarantee B pb x I n program seed bound correct
  constructor
  · intro y
    unfold solution
    split
    · exact seed.1
    · exact h.1 _
  intro y hy
  rw [hp,target,word_bits] at hy
  obtain ⟨f,hf⟩ := decoded hy.1
  rw [solution,hf]
  exact h.2 f ((performance (g x) hf).mp hy)

end CubicHP.Direction
