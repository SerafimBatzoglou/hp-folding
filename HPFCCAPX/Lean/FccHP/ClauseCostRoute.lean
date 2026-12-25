module

public import FccHP.ClauseCostPrior

/-! Apply one certified expander rotation at the exact occurrence count for this variable. The target port is converted back to its global literal number. -/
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

theorem route (p : Fast f) (h : Port.Routes L f)
    (a : Value src n) (e : ∀ s, Fin (n s) × Fin D)
    (u : Value src (fun s => (e s).1.val)) (v : Value src (fun s => (e s).2.val)) :
    Value src (fun s => (L (n s) (e s)).1.val) := by
  have w := (a.word.append (u.endpoint v)).apply p
  have b := w.congr (b := fun s => endpoint (L (n s) (e s)).1.val (L (n s) (e s)).2.val)
    (fun s => h (n s) (e s).1 (e s).2)
  exact b.fields.1

theorem Plan.wire (p : Plan src F) (u : Fast f) (h : Port.Routes L f)
    (e : ∀ s, Split.Port (l s) D) (a : Value src (fun s => (Split.var (e s).1).val))
    (b : Value src (fun s => (e s).2.val)) :
    Value src (fun s => (Split.var (Split.wire L (F s) (e s)).1).val) := by
  let z := fun s => (F s).name (e s).1
  let j := fun s => (Split.number (F s) (z s)).symm ⟨(e s).1,rfl⟩
  have c := (p.atSlot _ a).1
  have d := p.width (z := z) c
  have t : Value src (fun s => (j s).val) :=
    (p.prior (z := z) c a).congr fun s => rank _ _ _ rfl
  let port := fun s => (j s,(e s).2)
  have k := route u h d port t b
  refine (p.find (z := z) c (fun s => (L _ (port s)).1) k).congr ?_
  intro s
  have w : Split.tag (F s) (z s) (port s) = e s :=
    Prod.ext (congrArg Subtype.val ((Split.number (F s) (z s)).apply_symm_apply ⟨(e s).1,rfl⟩)) rfl
  have r := Split.wire_tag L (F s) (z s) (port s)
  rw [w] at r
  rw [r]
  rfl

theorem rotation : Port.Routes Split.graphs (Rotation.global true) :=
  (Rotation.certified true).2

end FccHP.ClauseCost
