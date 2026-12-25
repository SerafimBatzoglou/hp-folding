module

public import FccHP.ClauseCostGraph

/-! Each check has two symbols of four bits. Keep both positions even when the endpoints coincide. -/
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

structure Checks (src : S → Data) (T : ∀ s, Test.System (v s) (m s) W) : Prop where
  vars : Value src v
  count : Value src m
  pin : ∀ d, Read src m (fun s i => ((T s).name i d).val)
  table : ∀ b, Read src m (fun s i => ((T s).accepts i b).toNat)

def flatten (G : Iterate.System N) := Test.Symbols.flatten G.codec G.checks

theorem pins (p : Motion.Graph src G) (e : ∀ s, Fin (G s).tests)
    (q : Value src (fun s => (e s).val)) (d : Fin (2*4)) :
    Value src (fun s => ((flatten (G s)).name (e s) d).val) := by
  let u : Fin 2 × Fin 4 := finProdFinEquiv.symm d
  have w : Value src (fun s => ((G s).checks.name (e s) u.1).val) := by
    by_cases h : u.1 = 0
    · simpa only [Iterate.System.checks,h,ite_true] using left (e := e) p q
    simpa only [Iterate.System.checks,h,ite_false] using right (e := e) p q
  exact (constant src u.2.val).add ((constant src 4).mul w)

theorem checks (p : Motion.Graph src G) : Checks src (fun s => flatten (G s)) := by
  refine ⟨(names p).mul (constant _ 4),p.tests,?_,?_⟩
  · intro d
    obtain ⟨u,q⟩ := Batch.setup src (fun s => (G s).tests)
    exact pins (G := fun x : Batch.Items (fun s => (G s).tests) => G x.1) (GateTape.post p.raw _ u) (fun x => x.2) q d
  intro b
  let z := fun j : Fin 2 => (Iterate.booleans 4).symm (Test.Symbols.block 4 b j)
  obtain ⟨u,q⟩ := Batch.setup src (fun s => (G s).tests)
  exact answer (G := fun x : Batch.Items (fun s => (G s).tests) => G x.1)
    (e := fun x => x.2) (GateTape.post p.raw _ u) q (z 0,z 1)

end FccHP.ClauseCost
