module

public import SquareHP.BinaryProgram

/-! Correctness for the actual pair of maps. Use the companion's
    neutral map record and time predicate with the square objective.
    Its cubic objective and its correctness predicate are never used. -/
@[expose] public section
namespace SquareHP.Binary
open CubicHP.Machine CubicHP.BinarySource CubicHP.Ratios
variable {T : Task}

structure Correct (F : Maps T) : Prop where
  feasible : ∀ r x y, T.feasible x.val (F.solution r x y) = true
  close : ∀ r x y, meets (hp (F.target r x)) (F.ratio r) y →
    meets (T.instanceAt x (F.solution r x y)) r (F.solution r x y)

def APXHard : Prop :=
  ∀ U : Task, U.Approximation → ∃ F : Maps U, Correct F ∧ F.Effective

variable (A : T.Approximation) (H : Hardware T)

def maps : Maps T where
  ratio := Bridge.ratio A
  target r x := output (Bridge.program A H r x)
  solution r x := solve (Bridge.program A H r x) (A.seed x)

theorem correct : Correct (maps A H) := by
  constructor
  · intro r x y
    exact program_valid (Bridge.program_works A H r x) (A.good x).1 y
  intro r x y h
  exact program_close (Bridge.program_works A H r x) y h

theorem binary_transfer (U : Task) (B : U.Approximation) :
    ∃ F : Maps U, Correct F ∧ ∀ r x, ∀ f : Fold (word (F.target r x)),
      let y := F.solution r x (encode f)
      U.feasible x.val y = true ∧
        ((optimum (word (F.target r x)) : ℚ) ≤ (F.ratio r).val*f.score →
          ∀ z, U.feasible x.val z = true →
          if U.maximize then (U.value x.val z : ℚ) ≤ r.val * U.value x.val y
          else (U.value x.val y : ℚ) ≤ r.val * U.value x.val z) := by
  obtain ⟨D⟩ := hardware B
  let F := maps B D
  have c : Correct F := correct B D
  exact ⟨F,c,fun r x f => ⟨c.feasible r x _,fun h =>
    (c.close r x _ ((compare _ f).mpr h)).2⟩⟩

end SquareHP.Binary
