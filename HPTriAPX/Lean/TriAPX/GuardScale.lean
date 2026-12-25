module
public import TriAPX.OrdinaryBudget

/-! The scale of Section 5, including the reserve for nonguard H letters.
The two copies use disjoint label ranges 1–32 and 33–64. -/
@[expose] public section
namespace TriAPX.Slots

def tolerance (k : ℕ) (b : ℤ) :=
  10^6*(8*(k : ℤ)+1)*(100*spanBudget k 35600+b)

structure GuardScale (k : ℕ) where
  B₀ : ℤ
  R : ℤ
  live : 0 < k
  reserve : 1 ≤ B₀
  huge : 10^30*tolerance k B₀ ≤ R

namespace GuardScale
variable {k : ℕ} (S : GuardScale k)
def E := tolerance k S.B₀
def K (_S : GuardScale k) := 100*spanBudget k 35600
def charge := 8*(k : ℤ)*spanBudget k 35600 + 9*S.K+2

theorem ample : 10 ≤ S.K ∧ S.K ≤ S.charge ∧ 1000*(S.charge+S.B₀) ≤ S.E := by
  have g : 10 ≤ spanBudget k 35600 := by unfold spanBudget; omega
  have v : 0 ≤ 8*(k : ℤ)*spanBudget k 35600 :=
    mul_nonneg (by omega) (by omega)
  have := S.reserve
  have u : 0 ≤ (k : ℤ)*S.B₀ := mul_nonneg (by omega) (by omega)
  unfold charge K E tolerance
  refine ⟨by omega,by omega,?_⟩
  linarith

theorem scales : 10 ≤ S.E ∧ 10^18*S.E ≤ S.R ∧ S.K ≤ S.R := by
  have := S.ample
  have := S.reserve
  have : 10^30*S.E ≤ S.R := S.huge
  omega

def base (back : Bool) : ℕ := if back then 32 else 0

def unit (back : Bool) : Outer k 35600 :=
  Family.unit S.live (show base back ≤ 32 by unfold base; split <;> decide) S.scales.2.2

theorem labels (back : Bool) (r : Fin (4*k)) :
    (S.unit back).rack.markSize r = Family.tag (base back) k r :=
  Family.tagged S.live _ S.scales.2.2 r

theorem range (back : Bool) (a : PairId k) :
    base back < (S.unit back).frameText.tag a ∧
    (S.unit back).frameText.tag a ≤ base back + 32 := by
  change base back < (S.unit back).rack.markSize a.1 ∧
    (S.unit back).rack.markSize a.1 ≤ _
  rw [S.labels]
  exact Family.limits _ _ _

end GuardScale
end TriAPX.Slots
