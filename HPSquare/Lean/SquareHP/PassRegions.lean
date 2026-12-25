module

public import SquareHP.PassLevels

/-! Regions reserved for nested dips. Give earlier passes U of
    tolerance on every side. The visit itself may also use a wide
    vertical adjustment rectangle. Above the visit, go straight. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
variable {A : Instance} (P : A.Assignment) {i j t u : ℕ} {p : Site}

def dipL (i t : ℕ) := P.leftX i - A.s.lambdaZ + A.s.liftY t
def dipR (i t : ℕ) := P.rightX i + A.s.lambdaZ - A.s.liftY t
def dipY (i t : ℕ) := P.floorY i - 3*(A.s.lambdaZ/8) + A.s.liftY t
def visitL (i : ℕ) := P.leftX i-A.s.lambdaZ/2
def visitR (i : ℕ) := P.rightX i+A.s.lambdaZ/2

def dip (i t : ℕ) (p : Site) :=
  P.dipL i t-A.s.slack ≤ p.1 ∧ p.1 ≤ P.dipR i t+A.s.slack ∧ P.dipY i t-A.s.slack ≤ p.2

def coreDip (i t : ℕ) (x : ℤ) :=
  P.dipL i t+A.s.slack < x ∧ x < P.dipR i t-A.s.slack

def visitSpace (i : ℕ) (p : Site) :=
  P.visitL i-A.s.lambdaZ/16 ≤ p.1 ∧ p.1 ≤ P.visitR i+A.s.lambdaZ/16 ∧
  P.floorY i-A.s.slack ≤ p.2

def alongPass (i t : ℕ) (p : Site) :=
  ((A.s.passY t-A.s.slack ≤ p.2) ∨
    (t < A.s.visitAt i ∧ P.dip i t p) ∨ (t = A.s.visitAt i ∧ P.visitSpace i p)) ∧
  (t < A.s.visitAt i → P.coreDip i t p.1 → p.2 ≤ P.dipY i t+A.s.slack)

structure PassRegion (t : ℕ) (p : Site) : Prop where
  upper : p.2 ≤ A.s.passY t+A.s.slack
  within : ∀ i ∈ A.objects, P.inColumn i p.1 → P.alongPass i t p
  outside : (∀ i ∈ A.objects, ¬P.inColumn i p.1) → A.s.passY t-A.s.slack ≤ p.2

theorem dip_inside (h : A.s.isPass t) (d : P.dip i t p) : P.inColumn i p.1 := by
  have := A.s.lift_range h
  have := A.s.slack_gap
  unfold dip dipL dipR at d
  unfold inColumn
  omega

theorem visit_inside (d : P.visitSpace i p) : P.inColumn i p.1 := by
  have := A.s.slack_gap
  unfold visitSpace visitL visitR at d
  unfold inColumn
  omega

theorem inner_dip (ord : t < u) (s : P.dip i u p) :
    P.coreDip i t p.1 ∧ P.dipY i t+A.s.slack < p.2 := by
  have := A.s.lift_increase ord
  unfold dip dipL dipR dipY at s
  unfold coreDip dipL dipR dipY
  omega

theorem inner_visit (h : A.s.isPass t) (s : P.visitSpace i p) :
    P.coreDip i t p.1 ∧ P.dipY i t+A.s.slack < p.2 := by
  have := A.s.lift_range h
  have := A.s.slack_gap
  unfold visitSpace visitL visitR at s
  unfold coreDip dipL dipR dipY
  omega

theorem visit_includes (m : P.topRegion i p) : P.visitSpace i p := by
  have := A.s.slack_gap
  unfold topRegion at m
  unfold visitSpace visitL visitR
  omega

end SquareHP.Rails.Instance.Assignment
