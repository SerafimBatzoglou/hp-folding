module

public import CubicHP.TowerSymbol

/-! A uniform binary field and a local code at all power-of-two widths.
    The same binary coordinates are available to the witness decoder. -/
@[expose] public section
namespace CubicHP.Tower

open Clause

def ground (i : ℕ) := Chart.tower base i

def labeling (i : ℕ) : (ground i).E ≃ Assignment (2^i) :=
  (ground i).coords.trans
    (Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv 2).symm.toEquiv)

def level (i j : ℕ) {t u k w : ℕ} (a : 2^i = t) (b : 2^j = u)
    (width : t*(k+1) ≤ w) : (Fin u → Bool) × Fin (2^t) → Fin w → Bool := by
  subst t u
  exact symbol (Chart.tower (ground i).ok j) (labeling i) width

theorem level_ok (i j : ℕ) {t u k w : ℕ} (a : 2^i = t) (b : 2^j = u)
    (width : t*(k+1) ≤ w) (s : Finset (Fin u → Bool)) (le : s.card ≤ 2^k) :
    s.card * (2^t-k*(u-1)) ≤ ((s ×ˢ Finset.univ).image (level i j a b width)).card := by
  subst t u
  exact symbol_ok (Chart.tower (ground i).ok j) (labeling i) width s le

end CubicHP.Tower
