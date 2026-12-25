module

public import CubicHP.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! An approximately additive table has an additive correction at distance at most twice the error. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
variable {X : Type} [Fintype X] [DecidableEq X] {f g : Proof X} {η : ℚ}

def distance (f g : Proof X) := mean (fun x => cost (f x) (g x))
def Stable (f g : Proof X) (η : ℚ) :=
  ∀ h, (mean fun x => cost (diff f h x) (g h)) ≤ 2*η

theorem corrected (low : addError f ≤ η) : ∃ g, Stable f g η := by
  choose g hg using correction f
  exact ⟨g, fun h => (hg h).trans (by linarith)⟩

theorem Stable.linear (ok : Stable f g η) (small : 100*η < 1) (a b : Word X) :
    g (a+b) = g a + g b := by
  have tel (x : Word X) : diff f (a+b) x = diff f a x + diff f b (x+a) := by
    unfold diff
    rw [← add_assoc x]
    exact (show ∀ s t u : Bit, u+t = s+t+(u+s) from by decide) _ _ _
  have h (x : Word X) : cost (g (a+b)) (g a + g b) ≤
      cost (diff f (a+b) x) (g (a+b)) +
      (cost (diff f a x) (g a) + cost (diff f b (x+a)) (g b)) := by
    refine (triangle _ (diff f (a+b) x) _).trans (add_le_add ?_ ?_)
    · exact le_of_eq (cost_symm _ _)
    rw [tel]
    exact combine (· + ·) _ _ _ _
  have t := le_avg h
  simp only [avg_add] at t
  have e : (mean fun x => cost (diff f b (x+a)) (g b)) =
      mean fun x => cost (diff f b x) (g b) :=
    mean_perm (Equiv.addRight a) (fun x => cost (diff f b x) (g b))
  rw [e] at t
  apply exact_bit
  linarith [ok (a+b),ok a,ok b]

theorem Stable.close (ok : Stable f g η) (low : addError f ≤ η) (small : 100*η < 1) :
    distance f g ≤ 2*η := by
  have point (h : Word X) : cost (f h) (g h) ≤ 2 * mean (err f h) := by
    by_cases e : f h = g h
    · rw [e,self]
      have nn : 0 ≤ mean (err f h) := le_avg (fun _ => cost_nn _ _)
      linarith
    have eq (x : Word X) : cost (f h) (diff f h x) = err f h x := by
      rw [diff,err,add_comm x h]
      have z : ∀ a b c : Bit, a=c+b ↔ a+b=c := by decide
      simp only [cost,z (f h) (f x) (f (h+x))]
    have t := le_avg (fun x => triangle (f h) (diff f h x) (g h))
    simp only [eq,avg_add] at t
    have u : cost (f h) (g h) = 1 := ite_eq_right e
    linarith [ok h]
  exact (mean_mono point).trans ((avg_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left low (by norm_num)))

end CubicHP.LongCode
