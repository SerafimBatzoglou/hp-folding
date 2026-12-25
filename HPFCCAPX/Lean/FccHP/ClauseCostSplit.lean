module

public import FccHP.ClauseCostLink

/-! The bounded-occurrence formula has three variables per original clause. Its clause slots are the old slots followed by two implications per port. -/
@[expose] public section
namespace FccHP.ClauseCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

variable {L : Split.Library D} {f : Data → Data}

def literalAt (L : Split.Library D) (F : Formula M N) (d : Fin 3) :=
  Split.read F (Split.wire L F) d

theorem relabel (b : ∀ s, Fin (l s) ⊕ (Split.Port (l s) D × Bool) → ℕ)
    (p : Family src (fun s => (Number.fin (l s)).sum (ports (l s) D)) b) :
    Read src (fun s => Split.count D (l s)) (fun s i => b s ((Split.num (l s) D).symm i)) := by
  obtain ⟨g,v⟩ := Batch.setup src (fun s => Split.count D (l s))
  refine p.atRow (fun x : Batch.Items (fun s => Split.count D (l s)) => x.1) g (fun x => (Split.num (l x.1) D).symm x.2) ?_
  exact v.congr fun x => congrArg Fin.val ((Split.num (l x.1) D).apply_symm_apply x.2).symm

theorem expand (u : Fast f) (h : Port.Routes L f) (p : Plan src F) :
    Plan src (fun s => Split.build (F s) (Split.wire L (F s))) := by
  refine ⟨p.count.mul (constant _ 3),(constant _ (1+6*D)).mul p.count,?_,?_⟩
  · intro d
    refine relabel (D := D) (l := l) (fun s x => (Split.var (literalAt L (F s) d x).1).val)
      (Column.sum (e := fun s => Number.fin (l s)) (w := fun s => ports (l s) D) p.count _ ?_ ?_)
    · obtain ⟨_,q⟩ := Batch.setup src l
      exact (constant _ d.val).add ((constant _ 3).mul q)
    apply Column.family
    intro X r g c j w
    exact (entries u h (p.pull g c) j w d).1
  intro d
  refine relabel (D := D) (l := l) (fun s x => (literalAt L (F s) d x).2.toNat)
    (Column.sum (e := fun s => Number.fin (l s)) (w := fun s => ports (l s) D) p.count _ (p.sign d) ?_)
  apply Column.family
  intro X r g c j w
  exact (entries u h (p.pull g c) j w d).2

theorem expanded (p : Motion.Graph src G) :
    let A := fun s => Test.build (flatten (G s))
    Plan src (fun s => Split.build (A s) (Split.wire Split.graphs (A s))) :=
  expand (Rotation.certified true).1 rotation (compile p)

end FccHP.ClauseCost
