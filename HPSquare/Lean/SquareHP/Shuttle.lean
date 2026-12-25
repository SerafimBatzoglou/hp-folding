module

public import SquareHP.ThroughSweeps
public import SquareHP.SweepEnds

/-! From the west boundary of one visit column to the east boundary
    of the next in word order. The turns are outside both gates. -/
@[expose] public section
namespace SquareHP.Rails

theorem Size.pass_rise (s : Size) {t u : ℕ} (h : t < u) : s.passY t+10 < s.passY u := by
  have := s.pass_apart h
  have := s.big
  have := s.slack_lower
  omega

namespace Instance
variable (A : Instance) {i : ℕ}

def turnL := 400*A.s.unitZ
def turnR := A.stock.total+1200*A.s.unitZ
def homeY (i : ℕ) := A.s.passY (A.s.visitAt i)
def away (i : ℕ) := A.s.visitAt i+1
def awayY (i : ℕ) := A.s.passY (A.away i)

theorem turn_gap : A.turnL+10 < A.gateL ∧ A.gateR+10 < A.turnR := by
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold turnL turnR gateL gateR
  omega

theorem pass_pair (m : i ∈ A.objects) :
    A.s.isPass (A.away i) ∧ A.away i%2 = 0 ∧
    A.s.visitAt (i+1) = A.away i+1 ∧ A.homeY i+10 < A.awayY i ∧
    A.awayY i+10 < A.homeY (i+1) := by
  have := A.object_iff.mp m
  unfold homeY awayY away
  refine ⟨?_,?_,?_,A.s.pass_rise (by omega),A.s.pass_rise ?_⟩
  all_goals simp only [Size.isPass,Size.visitAt]; omega

namespace Assignment
open Draw
variable {A} (P : A.Assignment)

def shuttleLength (i : ℕ) :=
  P.sweepLength (A.s.visitAt i) A.gateL (P.colL i) +
  loopLength A.gateL A.gateR A.turnL A.turnR (A.homeY i) (A.homeY (i+1))
    (P.sweepLength (A.away i) A.gateL A.gateR) +
  P.sweepLength (A.s.visitAt (i+1)) (P.colR (i+1)) A.gateR

structure ShuttleRoom (i : ℕ) (S T U : Regions) : Prop where
  start : closedSpan A.gateL (P.colL i)
    (westPort A.gateL (A.homeY i)) (westPort (P.colL i) (A.homeY i))
    (P.PassRegion (A.s.visitAt i)) S
  loop : LoopSpace A.gateL A.gateR A.turnL A.turnR
    (A.homeY i) (A.awayY i) (A.homeY (i+1)) (P.PassRegion (A.away i)) T
  finish : closedSpan (P.colR (i+1)) A.gateR
    (westPort (P.colR (i+1)) (A.homeY (i+1))) (westPort A.gateR (A.homeY (i+1)))
    (P.PassRegion (A.s.visitAt (i+1))) U

theorem shuttle (m : i ∈ A.objects) (n : i+1 ∈ A.objects) :
    ∃ S T U, Bundle (westPort (P.colL i) (A.homeY i))
        (westPort (P.colR (i+1)) (A.homeY (i+1)))
        (fun _ => P.shuttleLength i) (throughSites S T U) ∧ P.ShuttleRoom i S T U := by
  obtain ⟨t,u,v,h,k⟩ := A.pass_pair m
  have w := (P.visit_sweeps m).2.route
  have e := (P.return_sweep t u).1.route
  have f := (P.visit_sweeps n).1.route
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have l := P.gate_room m
  have r := P.gate_room n
  have := P.col_order m
  have := P.col_order n
  have b : A.s.visitAt i < A.away i := Nat.lt_succ_self _
  obtain ⟨S,T,U,d,g,a,q⟩ := through_sweeps A.gates.1 A.turn_gap.1 A.turn_gap.2
    h k (by omega) (by omega) w e f
    (fun _ => P.pass_separate (A.visit_bound m) b)
    (fun _ => P.pass_separate t (by omega))
    (fun _ => P.pass_separate (A.visit_bound m) (by omega))
  exact ⟨S,T,U,d,g,a,q⟩

end Assignment
end Instance
end SquareHP.Rails
