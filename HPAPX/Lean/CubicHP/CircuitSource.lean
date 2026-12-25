module

public import CubicHP.CircuitCorrect

/-! Start at circuits deciding the actual threshold comparisons. A
    constructive amplification step suffices for the required recovery source. -/
@[expose] public section
namespace CubicHP.Amplify

open Clause Constraint Threshold BinarySource
variable {R C J n : ℕ} (A : Amplifier R C)
  (program : Fin J → Circuit (bits n))

def instanceAt (i : Fin J) := (program i).compile.problem
def encodedAt (i : Fin J) := A.amplify (instanceAt program i)
def rows (i : Fin J) := (encodedAt A program i).out.data

def candidate (i : Fin J) (y : (encodedAt A program i).out.State) :=
  BinarySource.extract n ((program i).compile.values ((encodedAt A program i).back y))

def Represents (I : Instance Candidate) (u v : ℕ) :=
  ∀ i x, (program i).run x = I.test u v i.val (BinarySource.extract n x)

variable (I : Instance Candidate) {u v : ℕ}
  (bounded : BinarySource.Bounded I n) (correct : Represents program I u v)

include bounded correct in
theorem satisfiable (i : Fin J) (yes : ∃ w, I.test u v i.val w = true) :
    (instanceAt program i).Sat := by
  obtain ⟨x,h⟩ := represents I bounded u v i.val yes
  obtain ⟨y,ok,_⟩ := (program i).complete x ((correct i x).trans h)
  exact ⟨y,ok⟩

include bounded correct in
theorem test_source : TestSource I (rows A program) (candidate A program) R u v := by
  refine ⟨fun i => (encodedAt A program i).out.pos,?_,?_⟩
  · intro i yes
    exact A.perfect _ (satisfiable program I bounded correct i yes) _
  intro i yes y few
  have ok := A.exact_recovery _ (satisfiable program I bounded correct i yes) y few
  exact (correct i _).symm.trans ((program i).sound _ ok)

end CubicHP.Amplify
