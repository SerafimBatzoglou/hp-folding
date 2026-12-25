module

public import SquareHP.VisitParts
public import SquareHP.Shuttles

/-! Substitute the actual mobile layout. The body terminals are its
    first and last mounted ranks, rather than its ideal box edges. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i : ℕ}

def portE (i : ℕ) := P.topOrigin i - (P.topPlan i).axisX 10 (P.topStart i)
def portW (i : ℕ) := P.topOrigin i - (P.topPlan i).axisX 10 (P.topEnd i)

def visitBox (i : ℕ) : Visit where
  a := P.colL i
  b := P.colR i
  V := P.visitL i
  X := P.visitR i
  W := P.portW i
  E := P.portE i
  h := P.level i
  floor := P.floorY i-A.s.slack
  Y := A.homeY i
  Z := A.s.unitZ
  d := A.s.lambdaZ/16
  M := A.markDrop

theorem top_ranks (i : ℕ) : P.topStart i < P.topEnd i := by
  unfold topStart topEnd finalGroup
  rw [(P.topPlan i).span_width]
  omega

theorem port_order (i : ℕ) : P.portW i < P.portE i :=
  sub_lt_sub_left (Int.ofNat_lt.mpr ((P.topPlan i).timer_mono 10 2 (P.top_ranks i))) _

theorem top_ports (i r : ℕ) :
    P.topTable i r (P.topStart i) = westPort (P.portE i) (P.level i) r ∧
    P.topTable i r (P.topEnd i) = westPort (P.portW i) (P.level i) r := by
  simp only [topTable,imageTable,Function.comp_apply,topMap,westbound,point,westPort,
    portE,portW,Size.Plan.axisX,Prod.mk.injEq]
  exact ⟨⟨trivial,by omega⟩,trivial,by omega⟩

theorem port_inside (m : i ∈ A.objects) :
    P.visitL i+A.s.lambdaZ/16 < P.portW i ∧ P.portE i < P.visitR i-A.s.lambdaZ/16 := by
  have u : P.portE i ≤ P.rightX i ∧ P.leftX i-A.s.slack ≤ P.portW i := P.top_span m
  have := A.s.slack_gap
  unfold visitL visitR
  omega

theorem visit_valid (m : i ∈ A.objects) : (P.visitBox i).Valid := by
  have := A.s.pass_position (A.visit_bound m)
  have := A.s.slack_gap
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  have := A.short_drop
  have := P.levels i
  obtain ⟨a,b⟩ := P.port_inside m
  simp only [Visit.Valid,visitBox]
  refine ⟨by omega,by omega,by omega,by omega,?_,a,P.port_order i,b,?_,by omega,?_⟩
  · unfold colL visitL; omega
  · unfold colR visitR; omega
  unfold Instance.homeY
  omega

end SquareHP.Rails.Instance.Assignment
