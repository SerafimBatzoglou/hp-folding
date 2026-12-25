module

public import FccHP.ValuationPush

/-! Old wire values are unchanged after a push. The new output is exactly the requested operation. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

variable (C : Circuit t n) (x y : Wire t n) (op : Bool → Bool → Bool) (w : Bits t)

theorem preserve : (push C x y op).state w ∘ keep = C.state w := by
  let f := (push C x y op).state w
  have ok : C.correct (f ∘ keep) := by
    intro i
    have e := (push C x y op).state_correct w i.castSucc
    change f (.inr i.castSucc) = (push C x y op).compute f i.castSucc at e
    simp only [Circuit.compute,push,side,selectGate_old] at e
    exact e
  exact C.forced _ ok

theorem previous (z : Wire t n) : (push C x y op).state w (keep z) = C.state w z :=
  congrFun (preserve C x y op w) z

theorem output : (push C x y op).accept w = op (C.state w x) (C.state w y) := by
  let f := (push C x y op).state w
  have e := (push C x y op).state_correct w (Fin.last n)
  change f (.inr (Fin.last n)) = (push C x y op).compute f (Fin.last n) at e
  simp only [Circuit.compute,push,side,selectGate_last] at e
  exact e.trans (congrArg₂ op (previous C x y op w x) (previous C x y op w y))
end FccHP.Valuation
