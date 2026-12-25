module

public import FccHP.ClauseCostOwner

/-! Compute occurrence counts, local ranks and the inverse map by bounded sums over all literal slots. -/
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

variable {z : ∀ s, Fin (v s)}

theorem Plan.prior (p : Plan src F) (a : Value src (fun s => (z s).val)) (q : Value src k) :
    Value src (fun s => Occurrence.prior (ClauseCost.owner (F s)) (z s) (k s)) := by
  unfold Occurrence.prior
  apply Unary.unarySum (p.count.mul (constant _ 3))
  intro X r g u j w
  have b := (p.pull g u).owner j w
  exact ((b.eq (reindex a g u)).mul (w.lt (reindex q g u))).congr
    fun x => by simp only [Fin.val_inj]

theorem Plan.width (p : Plan src F) (a : Value src (fun s => (z s).val)) :
    Value src (fun s => Split.Width (F s) (z s)) :=
  (p.prior (z := z) a (p.count.mul (constant _ 3))).congr fun _ => ClauseCost.width _ _

theorem Plan.find (p : Plan src F) (a : Value src (fun s => (z s).val))
    (i : ∀ s, Fin (Split.Width (F s) (z s))) (q : Value src (fun s => (i s).val)) :
    Value src (fun s => (Split.var (Split.label (F s) (z s) (i s))).val) := by
  have e : Value src (fun s => select (F s) (z s) (i s).val) := by
    unfold select
    apply Unary.unarySum (p.count.mul (constant _ 3))
    intro X r g u j w
    have b := p.pull g u
    have t := (b.owner j w).eq (reindex a g u)
    have y := (b.prior (z := fun x => z (g x)) (reindex a g u) w).eq (reindex q g u)
    exact ((t.mul y).mul w).congr fun _ => by simp only [Fin.val_inj]
  exact e.congr fun _ => select_eq _ _ _

end FccHP.ClauseCost
