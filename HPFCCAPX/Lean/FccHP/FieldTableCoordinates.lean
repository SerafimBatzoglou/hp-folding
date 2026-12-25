module

public import FccHP.FieldTableOps

/-! Recover the exact two coordinates used by the tower numbering. The first is the quotient and the second is the remainder. -/
@[expose] public section
namespace FccHP.FieldTable
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower QuadraticAlgebra
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}

variable {x y : ∀ s, (L s).F}

theorem Ops.add (p : Ops src L) (u : Element src L x) (v : Element src L y) :
    Element src L (fun s => x s + y s) := p.apply id (Program.input _) false x y u v

theorem Ops.mul (p : Ops src L) (u : Element src L x) (v : Element src L y) :
    Element src L (fun s => x s * y s) := p.apply id (Program.input _) true x y u v

theorem coordinates (L : Level K) (z : Next L.mark) :
    idOf L.next z = idOf L z.im + size K * idOf L z.re := rfl

theorem split (p : Ops src L) {z : ∀ s, Next (L s).mark}
    (w : Element src (fun s => (L s).next) z) :
    Element src L (fun s => (z s).re) ∧ Element src L (fun s => (z s).im) := by
  unfold Element at w
  have e (s : S) := finProdFinEquiv.symm_apply_apply
    ((L s).number.symm (z s).re,(L s).number.symm (z s).im)
  exact ⟨(w.div p.card).congr fun s => congrArg (fun u => u.1.val) (e s),
    (w.mod p.card).congr fun s => congrArg (fun u => u.2.val) (e s)⟩

theorem pack (p : Ops src L) {z : ∀ s, Next (L s).mark}
    (u : Element src L (fun s => (z s).re)) (v : Element src L (fun s => (z s).im)) :
    Element src (fun s => (L s).next) z := Value.add v (p.card.mul u)

end FccHP.FieldTable
