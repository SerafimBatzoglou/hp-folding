module

public import CubicHP.Forward
public import CubicHP.CodeExistence
import Mathlib.Tactic.Ring.Basic

/-! A near-optimal fold can be compared with any packing. The
    ratio 1 + a/B covers both the usual allowance and its doubling. -/
@[expose] public section
namespace CubicHP.Graph

theorem cost_bound {g j m B d h δ a : ℕ} (size : B*B ≤ g) (long : B ≤ m)
    (allow : a ≤ 2) (mass : h ≤ 1000*g*m)
    (witness : δ ≤ 100000*(m*g.sqrt + j*m + g)) (budget : B*d ≤ B*δ + a*(4*h)) :
    B*(d+g) ≤ 300000*m*(g+B*j) := by
  have root := (Nat.mul_le_mul_right g.sqrt (Nat.le_sqrt.mpr size)).trans (Nat.sqrt_le g)
  have bdy := Nat.mul_le_mul_left m root
  have endpt := Nat.mul_le_mul_right g long
  have wa := Nat.mul_le_mul_left B witness
  have err := Nat.mul_le_mul_right (4*h) allow
  rw [show B*(100000*(m*g.sqrt + j*m + g)) =
    100000*(m*(B*g.sqrt) + m*(B*j) + B*g) by ring] at wa
  rw [show 1000*g*m = 1000*(m*g) by ring] at mass
  rw [Nat.mul_add,show 300000*m*(g+B*j) = 300000*(m*g + m*(B*j)) by ring]
  omega

open Code
variable {g r : ℕ} (G : Graph g) (γ : Family r)
theorem fold_loss (big : 4096 ≤ r) (size : 2^(2*r) ≤ g)
    {f : Fold (G.codedWord γ)} {a : ℕ} (allow : a ≤ 2) (approx : Approx f a (2^r))
    {p : Finset (EdgeTriple g)} (pack : G.Packing p) :
    2^r*(f.deficit+g) ≤ 300000*(K (r^4)*packets r g)*(g+2^r*(g-p.card)) := by
  have sq : 2^r*2^r ≤ g := by rwa [← Nat.pow_add,← two_mul]
  have long : 2^r ≤ K (r^4)*packets r g := by
    have le := (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 2*r by omega)).trans
      (packets_min r g)
    exact le.trans (Nat.le_mul_of_pos_left _ (by unfold K; omega))
  obtain ⟨w,hw⟩ := G.forward (G.names γ) (Nat.pow_pos (by omega : 0 < r)) pack
  exact cost_bound sq long allow (G.coded_h γ).2 hw
    (approx.budget (G.syntax_word (G.names γ)).capped w)

end CubicHP.Graph
