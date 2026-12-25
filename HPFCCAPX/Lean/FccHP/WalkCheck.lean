module

public import FccHP.WalkRule

/-! At a given split read the left report on its prefix and the right report on the computed reverse path. -/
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

theorem check (p : Graph src B) (v : Value src (fun s => (z s).val))
    (w : Path Tags (2*t)) (r : Report Tags Table.Symbol t × Report Tags Table.Symbol t)
    (a b : Fin t) :
    Code src Number.bit (fun s => Power.check (motion (B s).src)
      (Normalize.rule (B s).src) (z s,w) r a b) := by
  have f := Program.fixed src (Number.path (2*t)) w
  have x := point (z := z) p v f (stepAt a).val
  have y := right (z := z) p v f a b
  let k := fun s => Power.point (motion (B s).src) (z s,w) (stepAt a).val
  let l := r.1 a (piece ((),w) 0 a.val (by omega))
  exact y.lookup (fun j s => (Number.bit.id
    (Normalize.rule (B s).src (k s,w (stepAt a)) (l,r.2 b j))).val)
    (fun j => rule (z := k) p x (w (stepAt a)) (l,r.2 b j))

theorem conjunction {I : Type} [Fintype I] [DecidableEq I] (f : I → S → Table.Bit)
    (h : ∀ i, Code src Number.bit (f i)) :
    Code src Number.bit (fun s => if ∀ i, f i s = 1 then 1 else 0) := by
  have w (u : Finset I) :
      Code src Number.bit (fun s => if ∀ i ∈ u, f i s = 1 then 1 else 0) := by
    induction u using Finset.induction_on with
    | empty => simpa using Program.fixed src Number.bit 1
    | @insert i u _ ih =>
      have a := join (h i) ih Number.bit (fun x y => if x = 1 ∧ y = 1 then 1 else 0)
      unfold Code at a ⊢
      refine a.congr ?_
      intro s
      simp only [Finset.forall_mem_insert]
      split_ifs <;> simp_all
  simpa using w Finset.univ

end FccHP.Motion
