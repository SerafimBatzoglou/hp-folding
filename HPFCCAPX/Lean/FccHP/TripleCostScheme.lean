module

public import FccHP.TripleCostRows

/-! Reassemble the matching index in the original order and expose all three element maps. -/
@[expose] public section
namespace FccHP.TripleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

abbrev order (l : ℕ) := (choices l).sum ((ClauseCost.pos l).sum (fills l))

theorem numbered (p : ClauseCost.Plan src F) (d : Torus.Side) :
    Family src (fun s => order (l s)) (fun s => get (F s) d) := by
  have a := p.count.mul (constant src 3)
  apply Column.sum (e := fun s => choices (l s))
    (w := fun s => (ClauseCost.pos (l s)).sum (fills (l s))) (a.mul (constant _ 2))
  · apply Column.family
    intro X r g u j w
    exact choice (p.pull g u) j w d
  apply Column.sum (e := fun s => ClauseCost.pos (l s)) (w := fun s => fills (l s)) a
  · apply Column.family
    intro X r g u j w
    exact special (p.pull g u) j w d
  apply Column.family
  intro X r g u j w
  exact fill (p.pull g u) j w d

theorem same (N : ℕ) (x : Row N) :
    (Clause.index N x).val = ((order N).id x).val := by
  cases x with
  | inl => rfl
  | inr r =>
    change 6*N + _ = N*3*2 + _
    rw [show 6*N = N*3*2 by omega]
    rfl

theorem compile (p : ClauseCost.Plan src F) : Plan src (fun s => scheme (F s)) := by
  refine ⟨(constant _ 6).mul p.count,(constant _ 21).mul p.count,?_⟩
  intro d
  let n := fun s => 21*l s
  obtain ⟨a,q⟩ := Batch.setup src n
  let j := fun x : Batch.Items n => (Clause.index (l x.1)).symm x.2
  have w : Index (Batch.codes src n) (fun x => order (l x.1)) j :=
    q.congr fun x => (congrArg Fin.val ((Clause.index (l x.1)).apply_symm_apply x.2).symm).trans (same _ _)
  exact ((numbered p d).atRow (fun x : Batch.Items n => x.1) a j w).congr fun x => by
    simp only [get,j,Equiv.apply_symm_apply]

end FccHP.TripleCost
