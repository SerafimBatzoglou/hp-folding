module

public import SquareFold.RunDemand
public import SquareFold.PriorityTest

/-! Apply the occupied-center and marked-run inequalities only to
rows that survived the earlier checks. -/
@[expose] public section
namespace SquareFold.Middle

def demandRow (m N L T b a J q : ℤ) : Bool :=
  priorityRow m N L T b a J q ||
    (let M := runCeiling m ((T+1)/2) (N-a) (L-b)
     let I := priorityI m M J q
     decide (4*(2*q-I) < v L T b a ∨
       (7 ≤ q ∧ M < m-2*q+I ∧ 8*q-J-2*I ≤ 6*M+6 ∧
         24*q-2*J-4*(m-M)+4 < q^2+q+2*I)))

def demandTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide ((T+1)/2 ≤ m ∧ b < a) &&
      allBetween (max 0 ((v L T b a+7)/8)) (U/2) (demandRow m N L T b a J))

variable {m N L W b a q I G : ℤ}

theorem demand_excludes
    (h : W ≤ m → Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (pay : W ≤ m → demand m (runCeiling m W (N-a) (L-b)) (j m N L (2*W-1) b a) q I G)
    (occupied : b < a → v L (2*W-1) b a ≤ 4*(2*q-I))
    (f : RunFlags N L (2*W-1) b a q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (bound : v L (2*W-1) b a ≤ 8*q)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (pass : demandTest m N L (2*W-1) b a = true) : False := by
  simp only [demandTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with no|⟨⟨size,lt⟩,ok⟩
  · omega
  rw [show (2*W-1+1)/2=W by omega] at size
  have g := h size
  have := g.low
  have := g.high
  have u := occupied lt
  have row := between ok (by omega) cap
  simp only [demandRow,Bool.or_eq_true,decide_eq_true_eq,show (2*W-1+1)/2=W by omega] at row
  have lo := g.necessary
  rcases row with old|bad|⟨big,many,bound,small⟩
  · exact priorityRow_excludes g f lt old
  · omega
  have := pay size (by omega) (by omega)
  have := g.linear big
  omega

end SquareFold.Middle
