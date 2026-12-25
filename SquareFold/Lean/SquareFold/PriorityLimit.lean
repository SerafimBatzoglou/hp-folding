module

public import SquareFold.PriorityPeaks
public import SquareFold.DeepTest

/-! Use both stronger trials to lower the run cap. For large q
combine the mixed product with concentration before bounding flags. -/
@[expose] public section
namespace SquareFold.Middle

def runCeiling (m W x y : ℤ) :=
  max ((m+1)/2) (max (2*(W-1)/3) (W-1-min x y))

def priorityI (m M J q : ℤ) :=
  let n := forcedI m (M+1) J q
  if 15 ≤ q then
    let d := 3*q-20
    max n (-((4*(depthBudget m (M+1) J q-q^2-q)-d*q)/(2*d-48)))
  else n

def priorityR (m M J q : ℤ) :=
  let I := priorityI m M J q
  let B := min (24*q-3*J-6*I) (depthBudget m (M+1) J q-18*I)
  if M < m-2*q+I then min B (16*q-2*J-4*I) else B

namespace Deep
variable {m M J q I G : ℤ} (h : Deep m (M+1) J q I G)
include h

theorem necessary : priorityI m M J q ≤ I := by
  have init := h.toRunBudget.forced
  unfold priorityI
  dsimp only
  split
  · rename_i k
    apply max_le init
    rw [Int.neg_le_iff,Int.le_ediv_iff_mul_le (by omega)]
    unfold depthBudget
    linarith only [h.depth,h.mixed (by omega)]
  exact init

theorem available : 2*G ≤ priorityR m M J q := by
  have lo := h.necessary
  have d := h.depth
  have a := h.ordinary
  unfold priorityR depthBudget
  dsimp only
  split
  · have := h.several (by omega)
    omega
  omega

end Deep
end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v m W : ℤ}

theorem bestRun_cap {e : ℕ} (p : (bestRun A B e:ℤ) ≤ v)
    (low : v < W) (b : W ≤ B.card) :
    (e:ℤ) ≤ max (2*(W-1)/3) (W-1-(B.card-units B:ℤ)) := by
  unfold bestRun bonus at p
  omega

theorem Priority.cap (p : Priority rev A B v) (low : v < W)
    (a : W ≤ A.card) (b : W ≤ B.card) :
    Peaks rev A B (runCeiling m W (A.card-units A) (B.card-units B)) := by
  unfold runCeiling
  constructor
  · intro y h
    have := bestRun_cap (p.1 _ h) low b
    omega
  intro x h
  have := bestRun_cap (p.2 _ h) low a
  omega

end SquareFold.Units
