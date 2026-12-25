module

public import FccHP.WalkCheck

/-! Compute the endpoint and all eligible split tests of the powered network, for any fixed formal report pair. -/
@[expose] public section
namespace FccHP.Motion
open Program Mix Normalize Power
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree} {t n : ℕ}

theorem powered (p : Graph src B) (v : Value src (fun s => (z s).val))
    (w : Path Tags (2*t)) (j : Power.Length t)
    (r : Report Tags Table.Symbol t × Report Tags Table.Symbol t) :
    Value src (fun s => ((Compare.poweredGraph (B s).src t).right ((z s,w),j)).val) ∧
    Code src Number.bit (fun s => (Compare.poweredGraph (B s).src t).test ((z s,w),j) r) := by
  refine ⟨point (z := z) p v (Program.fixed src (Number.path (2*t)) w) (j.val+1),?_⟩
  let f := fun (i : Fin t × Fin t) (s : S) =>
    if whenAt i.1 i.2 = j then Power.check (motion (B s).src)
      (Normalize.rule (B s).src) (z s,w) r i.1 i.2 else 1
  have h (i : Fin t × Fin t) : Code src Number.bit (f i) := by
    by_cases e : whenAt i.1 i.2 = j
    · simpa only [f,ite_eq_left e] using check (z := z) p v w r i.1 i.2
    simpa only [f,ite_eq_right e] using Program.fixed src Number.bit 1
  have a := conjunction f h
  unfold Code at a ⊢
  refine a.congr ?_
  intro s
  simp only [f,Prod.forall,Compare.poweredGraph,Power.powered,ite_eq_right_iff]

end FccHP.Motion
