module

public import FccHP.ClauseCostSelect

/-! Compute the literal and sign at an arbitrary numbered slot of a polynomial-time formula. -/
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

theorem Plan.pull (p : Plan src F) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) : Plan r (fun x => F (g x)) := by
  refine ⟨reindex p.vars g u,reindex p.count g u,?_,?_⟩
  · intro d
    obtain ⟨h,q⟩ := Batch.setup r (fun x => l (g x))
    exact (p.name d).atRow (fun x : Batch.Items (fun y => l (g y)) => g x.1) (GateTape.post u _ h) (fun x => x.2) q
  intro d
  obtain ⟨h,q⟩ := Batch.setup r (fun x => l (g x))
  exact (p.sign d).atRow (fun x : Batch.Items (fun y => l (g y)) => g x.1) (GateTape.post u _ h) (fun x => x.2) q

abbrev pos (n : ℕ) := (Number.fin n).prod (Number.fin 3)

theorem Plan.atSlot (p : Plan src F) (x : ∀ s, Occ (l s))
    (q : Value src (fun s => (Split.var (x s)).val)) :
    Value src (fun s => ((F s).name (x s)).val) ∧
    Value src (fun s => ((F s).sign (x s)).toNat) := by
  obtain ⟨h,k⟩ := Program.unpair (fun s => Number.fin (l s)) (fun _ => Number.fin 3)
    x (constant _ 3) q
  have a : Code src (Number.fin 3) (fun s => (x s).2) := k
  exact ⟨a.lookup (fun d s => ((F s).name ((x s).1,d)).val)
    (fun d => (p.name d).atRow id (Program.input _) (fun s => (x s).1) h),
    a.lookup (fun d s => ((F s).sign ((x s).1,d)).toNat)
    (fun d => (p.sign d).atRow id (Program.input _) (fun s => (x s).1) h)⟩

theorem Plan.owner (p : Plan src F) (j : ∀ s, Fin (l s*3))
    (q : Value src (fun s => (j s).val)) :
    Value src (fun s => (ClauseCost.owner (F s) (j s)).val) :=
  (p.atSlot (fun s => positions _ (j s)) (q.congr fun s =>
    congrArg Fin.val ((positions _).symm_apply_apply (j s)).symm)).1

end FccHP.ClauseCost
