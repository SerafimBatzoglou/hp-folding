module
public import TriAPX.OrdinaryFrame

/-! Remove the long gaps using actual H endpoints. The trip through
the interior contributes to volume. The A contact skips both gaps. -/
@[expose] public section
namespace TriAPX.Slots.Ordinary
variable {k : ℕ} {α : Type} [Fintype α] {B : Triples α} (U : Ordinary B k)

theorem atG :
    ((U.span 6).lo : ℤ) - (U.span 5).hi =
    U.A.elapsed (6*k) (by have := U.A.live; omega) U.A.postG := by
  have h : (U.lastIx 5).val + 1 = (U.firstIx 6).val := by
    change 5*k+k-1+1 = 6*k
    have := U.A.live
    omega
  exact U.difference h

theorem atL :
    ((U.span 7).lo : ℤ) - (U.span 6).hi =
    U.A.elapsed (7*k) (by have := U.A.live; omega) U.A.later := by
  have h : (U.lastIx 6).val + 1 = (U.firstIx 7).val := by
    change 6*k+k-1+1 = 7*k
    have := U.A.live
    omega
  exact U.difference h

theorem ends :
    U.frame.start = (U.span 1).lo ∧ U.frame.finish = (U.span 7).hi ∧
    U.frame.slit = (U.span 6).lo ∧ U.frame.B.front.hi = (U.span 4).hi := by
  have t := U.ordered (show (6 : Fin 8) < 7 by decide)
  have := U.span_bounds 6
  have := U.span_bounds 7
  refine ⟨rfl,?_,?_,rfl⟩
  · change max (U.span 7).hi (U.span 6).hi = _
    omega
  change min (U.span 7).lo (U.span 6).lo = _
  omega

theorem mass : 3*U.A.S.R^2-4*U.A.S.R ≤ (U.frame.volume : ℤ) := by
  rw [Frame.volume,U.ends.2.2.1,U.ends.2.2.2]
  have h := U.A.filling_time
  rw [←U.atG] at h
  have := U.ordered (show (4 : Fin 8) < 5 by decide)
  have := U.span_bounds 5
  omega

theorem outside :
    (U.I.hi.val : ℤ) - U.I.lo.val -
    ((U.span 6).lo - ((U.span 5).hi : ℤ)) -
    ((U.span 7).lo - ((U.span 6).hi : ℤ)) <
    8*(k : ℤ)*spanBudget k U.T + 5*U.A.S.K := by
  have h := U.A.frame_budget
  rw [←U.atG,←U.atL] at h
  have r : (U.A.frameText.s : ℤ) = U.A.framePath.len := U.A.frame_traces.length
  rw [U.I.width,r]
  omega

theorem perimeter : (U.frame.perimeter : ℤ) ≤
    6*U.A.S.R + (8*(k : ℤ)*spanBudget k U.T + 9*U.A.S.K+2) := by
  rw [Frame.perimeter,U.ends.1,U.ends.2.1,U.ends.2.2.1,U.ends.2.2.2]
  have h := U.A.long_time.2
  rw [←U.atL] at h
  have := U.outside
  have := U.ordered (show (1 : Fin 8) < 4 by decide)
  have := U.ordered (show (4 : Fin 8) < 5 by decide)
  have := U.ordered (show (6 : Fin 8) < 7 by decide)
  have := U.span_bounds 1
  have := U.span_bounds 4
  have := U.span_bounds 5
  have := U.span_bounds 6
  have := U.span_bounds 7
  omega

theorem bypass : U.frame.A.cost U.I.lo.val + U.I.hi.val - U.frame.A.rear.lo ≤
    8*(k : ℤ)*spanBudget k U.T + 5*U.A.S.K := by
  change ((U.span 1).hi : ℤ) - U.I.lo.val + 1 + U.I.hi.val - (U.span 7).lo ≤ _
  have := U.outside
  have := U.ordered (show (1 : Fin 8) < 5 by decide)
  have := U.span_bounds 5
  have := U.span_bounds 6
  omega

end TriAPX.Slots.Ordinary
