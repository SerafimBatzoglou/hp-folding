module

public import SquareFold.SwitchEstimate
public import SquareFold.FiniteCut

/-! Interface to the geometric part of the directed comparison.
Two lists per shift give twice a times the rounded bound T. End
losses for a priority are to be covered by four times p. -/
@[expose] public section
namespace SquareFold.Alignment.Reading

variable {α β : Type} (A B : Reading α β)

theorem directed (u : Bool) (a : A.a=B.a) (b : A.b=B.b) (e : A.size=B.size)
    {T p : ℤ} (draw : A.adjusted B u ≤ 2*A.a*T + 4*p) :
    Middle.v A.size T A.b A.a + A.countFlags*B.countFlags ≤ 4*p := by
  have h := (A.estimate B u a b e).trans draw
  unfold Middle.v
  unfold target at h
  linarith only [h]

theorem unflagged (u : Bool) (a : A.a=B.a) (b : A.b=B.b) (e : A.size=B.size)
    {T p : ℤ} (draw : A.adjusted B u ≤ 2*A.a*T + 4*p) :
    Middle.v A.size T A.b A.a ≤ 4*p := by
  have z : 0 ≤ A.countFlags*B.countFlags := mul_nonneg (flags_nonneg _) (flags_nonneg _)
  have := A.directed B u a b e draw
  omega

end SquareFold.Alignment.Reading
