module

public import SquareHP.GraphList
public import CubicHP.Squeeze

/-! The square folding loss satisfies the calibrated threshold
    inequality of the companion source, at its unchanged precision. -/
@[expose] public section
namespace SquareHP.Bridge
variable {g r a q J : ℕ} (G : CubicHP.Graph g) (pos : 0 < g)

theorem comparison_factor (h : 4096 ≤ r) :
    10^18 ≤ CubicHP.Graph.lossFactor 36 r := by
  apply (show 10^18 ≤ 10^50+192*36 by decide).trans
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem extract (h : CubicHP.Threshold.Ready q 36 J r)
    (size : 2^(2*r) ≤ g) (deg : G.degreeBound 36)
    {x : ℕ} (good : 0 < x) (mass : g ≤ 4*(r^100)^J*x)
    {p : Finset (CubicHP.EdgeTriple g)} (pack : G.Packing p)
    (tail : r^100*(g-p.card) ≤ 4*x)
    (f : Fold (target G pos)) (allow : a ≤ 2) (near : Approx f a (2^r)) :
    G.Packing (read G pos f) ∧ q*(g-(read G pos f).card) < x := by
  have le : 2^r ≤ g := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show r ≤ 2*r by omega)).trans size
  have cmp := recovery G pos f deg le allow near pack
  have loss := cmp.trans (Nat.mul_le_mul_right _ (comparison_factor h.big))
  exact ⟨packing G pos f,CubicHP.Threshold.squeeze h.tail h.error good mass tail loss⟩

end SquareHP.Bridge
