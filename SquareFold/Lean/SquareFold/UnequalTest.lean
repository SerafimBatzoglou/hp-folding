module

public import SquareFold.UnequalRuns
public import SquareFold.DemandTest

/-! Use separate isolation counts in the larger reading. -/
@[expose] public section
namespace SquareFold.Middle

def unequalRow (m N L T b a J q : ℤ) : Bool :=
  demandRow m N L T b a J q ||
    (let W := (T+1)/2
     let M := runCeiling m W (N-a) (L-b)
     let H := firstCapX W (N-a) (L-b)
     let I := priorityI m M J q
     let h := reserveY q (L-b) J L H M
     let E := N-2*q+I
     decide (7 ≤ q ∧ q+2 ≤ L-b ∧ H ≤ M ∧ H ≤ E ∧ 0 ≤ h ∧
       3*(4*q+2*m-J)+6*I < q^2+q+6*(E+h+min h (E-H))))

def unequalTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide ((T+1)/2 ≤ m ∧ b < a) &&
      allBetween (max 0 ((v L T b a+7)/8)) (U/2) (unequalRow m N L T b a J))

variable {m N L W b a q I G : ℤ}

theorem unequal_excludes
    (h : W ≤ m → Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (pay : W ≤ m → demand m (runCeiling m W (N-a) (L-b)) (j m N L (2*W-1) b a) q I G)
    (occupied : b < a → v L (2*W-1) b a ≤ 4*(2*q-I))
    (f : RunFlags N L (2*W-1) b a q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (bound : v L (2*W-1) b a ≤ 8*q)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (extra : W ≤ m → 7 ≤ q → q+2 ≤ L-b →
      let J := j m N L (2*W-1) b a
      let M := runCeiling m W (N-a) (L-b)
      let H := firstCapX W (N-a) (L-b)
      let u := reserveY q (L-b) J L H M
      ∀ z : ℤ, z ≤ I → let E := N-2*q+z
                       H ≤ M → H ≤ E → 0 ≤ u →
                        q^2+q+6*(E+u+min u (E-H)) ≤ 3*(4*q+2*m-J)+6*z)
    (pass : unequalTest m N L (2*W-1) b a = true) : False := by
  simp only [unequalTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with no|⟨⟨size,lt⟩,ok⟩
  · omega
  rw [show (2*W-1+1)/2=W by omega] at size
  have g := h size
  have := g.low
  have := g.high
  have u := occupied lt
  have row := between ok (by omega) cap
  simp only [unequalRow,Bool.or_eq_true,decide_eq_true_eq,show (2*W-1+1)/2=W by omega] at row
  rcases row with row|⟨big,dense,order,ge,pos,lt⟩
  case inr => exact lt.not_ge (extra size big dense _ g.necessary order ge pos)
  simp only [demandRow,Bool.or_eq_true,decide_eq_true_eq,show (2*W-1+1)/2=W by omega] at row
  have lo := g.necessary
  rcases row with old|bad|⟨big,many,bound,small⟩
  · exact priorityRow_excludes g f lt old
  · omega
  have := pay size (by omega) (by omega)
  have := g.linear big
  omega

end SquareFold.Middle
