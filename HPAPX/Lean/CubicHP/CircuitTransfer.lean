module

public import CubicHP.NormalizeFixed

/-! Deterministic transfer from threshold circuits, with every amplifier and coding parameter supplied internally. -/
@[expose] public section
namespace CubicHP.CircuitTransfer

open Amplify Threshold BinarySource Ratios Normalize

variable {J n : ℕ} (program : Fin J → Circuit (bits n))

def target := Amplify.word amplifier program
def solution (I : Instance Candidate) (f : Fold (target program)) :=
  Amplify.answer amplifier program I f

/-- Satisfiability-preserving amplification and recovery for arbitrary
    nonempty systems of ternary tests, without a tester premise. -/
theorem recovery (P : Problem) (yes : P.Sat) :
    let S := amplifier.amplify P
    S.out.Sat ∧ ∀ y, threshold * S.out.errors y < S.out.rows → P.accepts (S.back y) :=
  ⟨amplifier.perfect P yes _, fun y hy => amplifier.exact_recovery P yes y hy⟩

/-- Mathematical transfer for binary candidates. Running-time certification
    and uniform generation of the supplied circuits are separate obligations. -/
theorem guarantee (B : ℕ) (pb : 0 < B) :
    let g := ratioIso (Q threshold) 36 pb
    ∀ x : Factor,
    let v := precision B x
    let J := tests B v
    ∀ (I : Instance Candidate) (n : ℕ) (c : Fin J → Circuit (bits n)),
      I.ratio B 1 I.seed →
      Bounded I n →
      Represents c I (v+1) v →
      (∀ f : Fold (target c), I.feasible (solution c I f) = true) ∧
      (∀ f : Fold (target c), close (g x) f → meets I x (solution c I f)) :=
  Amplify.guarantee amplifier B pb

end CubicHP.CircuitTransfer
