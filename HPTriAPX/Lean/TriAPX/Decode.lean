module
public import TriAPX.Clause

/-! One executable assignment, shared by every level. The remaining
soundness obligation is to build a ClauseRow for every unaffected
clause from actual shortened paths in the constructed word. -/
@[expose] public section
namespace TriAPX
open Finset

structure Variables (w : Word) (v : ℕ) where
  unit : Fin v → LocalUnit w
  column : Fin v → ℤ

abbrev Formula (v n : ℕ) := Fin n → Clause v

def failures {v n : ℕ} (F : Formula v n) (a : Assignment v) :=
  univ.filter fun i => ¬(F i).trueAt a

variable {w : Word} {v n k s p d : ℕ} {f : Fold w} {E R M m : ℤ}

def Variables.read (X : Variables w v) (cap : Isolated w) (D : RoofData f)
    (E R M : ℤ) : VarData v := fun i =>
  ((X.unit i).decode cap f).map fun P => (D.read E R P M,X.column i)

theorem Variables.read_at (X : Variables w v) (cap : Isolated w) (D : RoofData f)
    (E R M : ℤ) {i : Fin v} {P : ContactPair f} (got : (X.unit i).decode cap f = some P) :
    X.read cap D E R M i = some (D.read E R P M,X.column i) := by
  rw [read,got]
  rfl

def Roof.assignment (U : Roof w k) (X : Variables w v)
    (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (E R M : ℤ) (f : Fold w) : Assignment v :=
  match U.recover cap odd tail f with
  | none => fun _ => false
  | some D => rounding M (X.read cap D E R M)

variable {L : Level w p} {W V : Wall w}

/-- The deficient-fold branch only needs the total clause count.
On the other branch the conclusion holds on every level for the
same assignment. Incidence and row realizations remain hypotheses. -/
theorem Incidence.decode_budget (I : Incidence L W V n d) (U : Roof w k)
    (X : Variables w v) (F : Formula v n)
    (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s) (sz : U.Sized E R)
    (positive : 1 ≤ d) (density : L.n ≤ 242*n)
    (front : W.front = true) (rear : V.front = false) (guards : 200*n ≤ k)
    (rows : deficit f < 2*n → ∀ D, U.recover cap odd tail f = some D →
      U.Recovered D E R → W.Fits D E R ∧ V.Fits D E R ∧
        ∀ i, i ∉ I.affected f → Nonempty (ClauseRow M m (X.read cap D E R M) (F i))) :
    (failures F (U.assignment X cap odd tail E R M f)).card*p ≤
      (41*deficit f*p + 968*n)*d := by
  apply I.transfer U cap odd tail sz positive density front rear guards
  intro small D got recovered
  obtain ⟨x,y,h⟩ := rows small D got recovered
  refine ⟨x,y,?_⟩
  intro i hi
  by_contra unaffected
  obtain ⟨row⟩ := h i unaffected
  apply (mem_filter.mp hi).2
  rw [Roof.assignment,got]
  exact row.satisfied

end TriAPX
