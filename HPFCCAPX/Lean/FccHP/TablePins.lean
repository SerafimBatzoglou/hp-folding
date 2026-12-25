module

public import FccHP.TableNetwork

/-! Read any designated input bit directly, with one unary conversion per access. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {V I A : Type}

namespace Network
variable (G : Network V I A) (p : Pins V A)

def agrees (a : V → A) (b : V → Bit) := ∀ v k, p v = some k → a v = k (b v)

theorem view_lift (a : V → A) (b : V → Bit) (h : agrees p a b) :
    view p (G.lift p a b) = G.extend a := by
  funext u
  rcases u with ⟨v,x⟩|⟨i,x⟩
  · cases e : p v with
    | none => simp [view,raw,convert,e,lift,extend]
    | some k => simp [view,raw,convert,e,lift,extend,h v k e]
  rfl

theorem visible (a : V → A) (b : V → Bit) {v : V} {k : Bit → A} (h : p v = some k) :
    G.lift p a b (pin I v) = b v := by simp [lift,pin,h]

variable [Fintype A] [DecidableEq A] (d : A) (r : Slot V I A → Bit)

def labels (v : V) := decode d (fun x => view p r (.inl (v,x)))

theorem labels_visible {v : V} {k : Bit → A} (h : p v = some k) :
    labels p d r v = k (r (pin I v)) := by
  have t : (fun x => view p r (.inl (v,x))) = eval (k (r (pin I v))) := by
    funext x
    simp [view,raw,convert,eval,pin,h]
  rw [labels,t]
  exact eval_decode d _

theorem labels_agree : agrees p (labels p d r) (fun v => r (pin I v)) :=
  fun _ _ h => labels_visible p d r h

theorem labels_lift (a : V → A) (b : V → Bit) (h : agrees p a b) :
    labels p d (G.lift p a b) = a := by
  funext v
  unfold labels
  rw [G.view_lift p a b h]
  exact eval_decode d (a v)

end Network

end FccHP.Table
