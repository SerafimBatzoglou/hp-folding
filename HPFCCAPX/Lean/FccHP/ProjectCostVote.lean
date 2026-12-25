module

public import FccHP.ProjectCostCandidate

/-! Compute the two counts in each original variable's fiber and choose true only for a strict majority. -/
@[expose] public section
namespace FccHP.ProjectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Physical (Rows Holds holds every existsFin allCells someCell le Cell)
open ProbeCost (row tally)
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Clause
variable {l v : S → ℕ} {F : ∀ s, Formula (v s) (l s)}
  {w : ∀ s, Selection (Torus.count (6*l s) (21*l s))}
  {y : ∀ s, Assignment (v s)}

variable {q : ∀ s, Assignment (l s*3)} {z : ∀ s, Fin (v s)}

theorem groupCount (h : ClauseCost.Plan src F) (b : Bits src q)
    (u : Value src (fun s => (z s).val)) (d : Bool) :
    Value src (fun s => (Split.group (F s) (Split.pull (l s) (q s)) (z s) d).card) := by
  let H := fun s (x : Occ (l s)) => (F s).name x = z s ∧ Split.pull (l s) (q s) x = d
  have v : Rows src (fun s j => H s (positions (l s) j)) := by
    constructor
    intro X r g a i w
    let k := fun y => positions (l (g y)) (i y)
    have y : Value r (fun s => (Split.var (k s)).val) :=
      w.congr (fun s => congrArg Fin.val ((positions _).symm_apply_apply (i s)).symm)
    have t := ((h.pull g a).atSlot k y).1
    have f := Physical.equal (u := fun s => (F (g s)).name (k s)) (v := fun s => z (g s))
      t (reindex u g a)
    have e := (b.pull g a).atIndex (fun s => Split.var (k s)) y
    refine f.and ((holds (e.eq (constant _ d.toNat))).iff ?_)
    intro s
    change (q (g s) (Split.var (k s))).toNat = d.toNat ↔ q (g s) (Split.var (k s)) = d
    cases q (g s) (Split.var (k s)) <;> cases d <;> decide
  refine (v.count (h.count.mul (constant _ 3))).congr ?_
  intro s
  rw [Equiv.sum_comp (positions (l s)) (fun i => Physical.mark (H s i))]
  simp only [H,Physical.mark_eq,flag,Split.group,fiber,Finset.filter_filter,Finset.card_filter]

theorem vote (h : ClauseCost.Plan src F) (b : Bits src q) :
    Bits src (fun s => Split.vote (F s) (Split.pull (l s) (q s))) := by
  refine PolyCost.write (f := fun s => Split.vote (F s) (Split.pull (l s) (q s))) h.vars (row _ ?_)
  intro X r g a i w
  have t := groupCount (z := i) (h.pull g a) (b.pull g a) w
  exact ((t false).lt (t true)).congr fun _ => by simp [Split.vote,Bool.toNat,flag]
end FccHP.ProjectCost
