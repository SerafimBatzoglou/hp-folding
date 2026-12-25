module

public import FccHP.ClauseCostLiteral

/-! Access both columns of Test.build in its original clause order. No restriction is placed on variable repetitions. -/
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

structure Plan (src : S → Data) (F : ∀ s, Formula (v s) (l s)) : Prop where
  vars : Value src v
  count : Value src l
  name : ∀ d, Read src l (fun s i => ((F s).name (i,d)).val)
  sign : ∀ d, Read src l (fun s i => ((F s).sign (i,d)).toNat)

variable {T : ∀ s, Test.System (v s) (m s) W}

theorem entry (p : Checks src T) (d : Fin 3) :
    Read src (fun s => Test.length (m s) W) (fun s i => ((Test.build (T s)).name (i,d)).val) ∧
    Read src (fun s => Test.length (m s) W) (fun s i => ((Test.build (T s)).sign (i,d)).toNat) := by
  let n := fun s => Test.length (m s) W
  let g := fun x : Batch.Items n => x.1
  let r := fun x : Batch.Items n => (Test.row (m x.1) W).symm x.2
  obtain ⟨u,q⟩ := Batch.setup src n
  obtain ⟨a,b⟩ := fields (m := fun x => m (g x)) (W := W) (r := r)
    (q.congr fun x => congrArg Fin.val ((Test.row (m x.1) W).apply_symm_apply x.2).symm)
  let f := fun j : Test.Pattern W × Test.Step W => fun x : Batch.Items n =>
    Test.literal (T x.1) d (((r x).1.1,j.1),j.2)
  have z := literal p g u (fun x => (r x).1.1) a d
  exact ⟨b.lookup (fun j x => (f j x).1.val) (fun j => (z j.1 j.2).1),
    b.lookup (fun j x => (f j x).2.toNat) (fun j => (z j.1 j.2).2)⟩

theorem build (p : Checks src T) : Plan src (fun s => Test.build (T s)) :=
  ⟨p.vars.add ((p.count.mul (constant _ (2^W))).mul (constant _ (W+1))),
   (constant _ (Test.factor W)).mul p.count,fun d => (entry p d).1,fun d => (entry p d).2⟩

theorem compile (p : Motion.Graph src G) :
    Plan src (fun s => Test.build (flatten (G s))) := build (checks p)

end FccHP.ClauseCost
