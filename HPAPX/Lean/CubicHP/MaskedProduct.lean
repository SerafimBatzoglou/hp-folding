module

public import CubicHP.DecodePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! Masked multiplication and one prescribed value force evaluation at an accepting point. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
variable {X : Type} [Fintype X] [DecidableEq X] {f g : Proof X} {η : ℚ}

def masked (f : Proof X) (h : Word X) (v : Bit) :=
  mean fun c => cost (diff f h c) v
def productError (f : Proof X) := mean fun a => mean fun b =>
  masked f (a*b) (f a*f b)

theorem Stable.read (ok : Stable f g η) (h : Word X) (v : Bit) :
    cost (g h) v ≤ 2*η + masked f h v := by
  have t := le_avg fun x => triangle (g h) (diff f h x) v
  simp only [avg_add,cost_symm (g h) (diff f h _)] at t
  exact t.trans (add_le_add (ok h) le_rfl)

theorem Stable.product (ok : Stable f g η)
    (close : distance f g ≤ 2*η) (low : productError f ≤ η) :
    mulError g ≤ 7*η := by
  have pointwise (a b : Word X) :
      cost (g (a*b)) (g a*g b) ≤ (2*η + masked f (a*b) (f a*f b)) +
        (cost (f a) (g a) + cost (f b) (g b)) :=
    (triangle _ (f a*f b) _).trans (add_le_add (ok.read _ _) (combine (· * ·) _ _ _ _))
  have t := mean_mono fun a => mean_mono (pointwise a)
  simp only [avg_add,mean_const] at t
  unfold distance at close
  unfold productError at low
  unfold mulError
  linarith

theorem select (r : Word X) (small : 100*η < 1)
    (low : addError f ≤ η) (prod : productError f ≤ η) (rel : masked f r 1 ≤ η) :
    ∃ x : X, r x = 1 ∧ Stable f (atPoint x) η := by
  obtain ⟨g,ok⟩ := corrected low
  have mult := ok.product (ok.close low small) prod
  have good : g r = 1 := exact_bit (by linarith [ok.read r 1])
  obtain ⟨x,hx,rfl⟩ := point g (ok.linear small)
    (rigid g (ok.linear small) (by linarith)) r good
  exact ⟨x,hx,ok⟩

end CubicHP.LongCode
