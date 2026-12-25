module

public import CubicHP.StackFinish

/-! Uniform programs with fixed-parameter polynomial runtime on promised inputs. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Polynomial NPComplete.CookLevin
variable {U V R : Type} {k : U → R} {x y z : U → Tape}

/-- One program handles every parameter. Only its runtime polynomial may depend on it. -/
def Fast (key : U → R) (src dst : U → Tape) : Prop :=
  ∃ p, ∀ r, ∃ P : Polynomial ℕ, ∀ u, key u = r →
    Acts p (src u) (dst u) (P.eval (src u).length)

def Bounds (key : U → R) (src : U → Tape) (w : U → ℕ) : Prop :=
  ∀ r, ∃ P : Polynomial ℕ, ∀ u, key u = r → w u ≤ P.eval (src u).length

namespace Fast

theorem size (h : Fast k x y) : Bounds k x (fun u => (y u).length) := by
  intro r
  obtain ⟨_,a⟩ := h
  obtain ⟨P,b⟩ := a r
  refine ⟨X + P,fun u e => ?_⟩
  rw [eval_add,eval_X]
  exact (b u e).size

theorem refl (k : U → R) (x : U → Tape) : Fast k x x := by
  refine ⟨.skip,fun _ => ⟨C 1,fun _ _ => ?_⟩⟩
  rw [eval_C]
  exact Acts.skip _

theorem trans (h : Fast k x y) (g : Fast k y z) : Fast k x z := by
  obtain ⟨p,a⟩ := h
  obtain ⟨q,b⟩ := g
  refine ⟨p ;;ₛ q,fun r => ?_⟩
  obtain ⟨P,c⟩ := a r
  obtain ⟨Q,d⟩ := b r
  refine ⟨P + Q.comp (X+P) + C 1,fun u e => ?_⟩
  rw [eval_add,eval_add,eval_C,eval_comp,eval_add,eval_X]
  exact (c u e).seq ((d u e).weaken (eval_mono_nat Q (c u e).size))

theorem pull (h : Fast k x y) (f : V → U) :
    Fast (fun v => k (f v)) (fun v => x (f v)) (fun v => y (f v)) := by
  obtain ⟨p,a⟩ := h
  refine ⟨p,fun r => ?_⟩
  obtain ⟨P,b⟩ := a r
  exact ⟨P,fun v => b (f v)⟩

theorem congr (h : Fast k x y) (e : ∀ u, y u = z u) : Fast k x z := funext e ▸ h

variable {f : U → V} {b : V → Tape}

theorem computes (h : Fast k x (fun u => b (f u))) : Computes x b f := by
  obtain ⟨p,a⟩ := h
  apply Stack.uniform (p := p ;;ₛ finish)
  intro u
  obtain ⟨_,c⟩ := a (k u)
  obtain ⟨t,_,w⟩ := c u rfl []
  exact ⟨_,w.seq (finish_run _)⟩

theorem poly (r : R) (h : Fast (fun _ => r) x (fun u => b (f u))) : Poly x b f := by
  obtain ⟨p,a⟩ := h
  obtain ⟨P,c⟩ := a r
  apply Stack.poly (p := p ;;ₛ finish) (P := P + C 6 * (X+P) + C 13)
  intro u
  obtain ⟨t,le,w⟩ := c u rfl []
  refine ⟨_,?_,w.seq (finish_run _)⟩
  simp only [eval_add,eval_mul,eval_C,eval_X]
  have := (c u rfl).size
  dsimp only at this
  omega

end Fast

end CubicHP.Machine.Stack
