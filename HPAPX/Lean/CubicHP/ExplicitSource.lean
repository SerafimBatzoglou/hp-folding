module

public import CubicHP.TowerWitness

/-! Compose the actual witness codec, finite alphabet conversion and
    expander edges into a threshold source. No per-instance choices of these data. -/
@[expose] public section
namespace CubicHP.Tower

open Clause Constraint Alphabet Threshold Expansion BinarySource
variable {J k s : ℕ} {l m : Fin J → ℕ} {n : ℕ}

def predicate (I : Instance Candidate) (n u v i : ℕ) :=
  accept (pos n) (fun b => I.test u v i (BinarySource.extract n b))

abbrev System (l m : Fin J → ℕ) (k s n : ℕ) :=
  ∀ i, Queries (l i) (length (bits n)) (m i) k s

variable (U : System l m k s n)

def testsFor (i : Fin J) := binary (U i)
def edges (i : Fin J) := globalEdges Mix.family (formulas (testsFor U) i)
def recover (i : Fin J) (y : Assignment (Alphabet.size (length (bits n)) (m i) s)) :=
  BinarySource.extract n ((codec (pos n)).decode (y ∘ designated (m i) s))

def components := compiled (testsFor U) (edges U)
def readAnswers := answers (testsFor U) (recover (m := m) (n := n) (s := s)) (edges U)

def Q (R k s : ℕ) := denominator (32*R) (Alphabet.width k s) (2*(Mix.degree*Mix.degree)) 1

variable (I : Instance Candidate) {R u v : ℕ}

theorem source_explicit (bound : Bounded I n)
    (test : ∀ i, TestsFor (U i) (fun y => predicate I n u v i.val y = true) R) :
    Source I (components U) (readAnswers U) (Q R k s) 36 u v := by
  let C := fun _ : Fin J => codec (pos n)
  let inp := fun i => designated (t := length (bits n)) (m i) s
  let enc := fun _ : Fin J => BinarySource.extract n
  have h : Tested I (testsFor U) C enc inp R u v := by
    constructor
    · exact fun _ => Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 2))
    · exact fun i => represents I bound _ _ i.val
    intro i
    have eq : (fun y => predicate I n u v i.val y = true) = encoded I C enc u v i :=
      funext fun y => propext (accept_iff (pos n) _ y)
    rw [← eq]
    exact converted _ (test i)
  have a := Constraint.source I (testsFor U) C enc inp h
  have b := to_three I (testsFor U) _ a
  have split := split_source I _ _ (edges U)
    (fun i => (local_bounds Mix.family _ Mix.family_ok).expands) b
  exact formula_source _ _ I split

end CubicHP.Tower
