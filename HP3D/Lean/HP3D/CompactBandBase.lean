module

public import HP3D.CompactPolarBase
public import HP3D.CompactPatternTable

/-! Changing the coordinate dimension preserves the first ten masses and their cubic. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
open HP3D.Wide
open HP3D.Profile.Compact.Polar (Atom asTensor indexed)

def enlarge (m : ℕ) (l : List Atom) :=
  l.map fun t => { t with w := (m:ℤ)*t.w }

theorem preserved {n r : ℕ} (u : 10 ≤ n) (v : 10 ≤ r)
    {p q : ℕ → ℝ} (h : ∀ i < 10, q i = p i)
    (m : ℕ) {l : List Atom} (ok : indexed 10 l) :
    Tensor.polynomial n q (asTensor (enlarge m l)) =
      m*Tensor.polynomial r p (asTensor l) := by
  induction l with
  | nil => simp [Tensor.polynomial,asTensor,enlarge]
  | cons t l ih =>
    simp only [indexed,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨a,b,c⟩,d⟩ := ok
    let tri := (Scan.unit t.i,Scan.unit t.j,Scan.unit t.k)
    change (↑((m:ℤ)*t.w):ℝ)*Tensor.monomial n q tri + Tensor.polynomial n q (asTensor (enlarge m l)) =
      m*((t.w:ℝ)*Tensor.monomial r p tri + Tensor.polynomial r p (asTensor l))
    simp only [tri,Tensor.monomial,Cube.basis (a.trans_le u),Cube.basis (a.trans_le v),
      Cube.basis (b.trans_le u),Cube.basis (b.trans_le v),Cube.basis (c.trans_le u),
      Cube.basis (c.trans_le v),h _ a,h _ b,h _ c,ih d,Int.cast_mul,Int.cast_natCast]
    ring

theorem scale_base {n r m s : ℕ} (u : 10 ≤ n) (v : 10 ≤ r)
    {p q : ℕ → ℝ} (h : ∀ i < 10, q i = p i)
    (pos : 0 < m) {l : List Atom} (ok : indexed 10 l) :
    Cube.baseValue n q (m*s) (asTensor (enlarge m l)) = Cube.baseValue r p s (asTensor l) := by
  rw [Cube.baseValue,Cube.baseValue,preserved u v h m ok,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast pos.ne')

end Pattern
end
end HP3D.Profile.Compact
