module

public import SquareHP.ObjectHeight

/-! Expanded columns do not touch. Any frame square that can project
    into one of them must be a supporting bar of the assigned frame,
    even after the proved cumulative drawing error is added. -/
@[expose] public section
namespace SquareHP.Rails

theorem Size.slack_gap (s : Size) : 0 < s.slack ∧ 10000*s.slack < s.passStep ∧
    16*s.passStep ≤ s.lambdaZ ∧ 100000*s.slack < s.lambdaZ := by
  have p := s.pass_large
  have q := s.slack_lower
  have t := s.big
  have u := le_mul_of_one_le_left (show 0 ≤ s.passStep by omega)
    (show 1 ≤ (s.objectCount:ℤ)+1 by omega)
  have r := s.pass_round.1
  rw [mul_assoc] at r
  omega

namespace Instance.Assignment
variable {A : Instance} (P : A.Assignment) {i j f g : ℕ} {x : ℤ}

def inColumn (i : ℕ) (x : ℤ) :=
  P.leftX i-A.s.lambdaZ ≤ x ∧ x ≤ P.rightX i+A.s.lambdaZ

theorem in_berth (m : i ∈ A.objects) (col : P.inColumn i x) :
    P.berthL i+A.s.lambdaZ ≤ x ∧ x ≤ P.berthR i-A.s.lambdaZ := by
  have := P.inset_ok m
  unfold inColumn leftX rightX at col
  omega

theorem column_gap (m : i ∈ A.objects) (n : j ∈ A.objects) (ne : i ≠ j) :
    P.rightX i+A.s.lambdaZ + 60*A.s.unitZ ≤ P.leftX j-A.s.lambdaZ ∨
    P.rightX j+A.s.lambdaZ + 60*A.s.unitZ ≤ P.leftX i-A.s.lambdaZ := by
  have := P.inset_ok m
  have := P.inset_ok n
  have := P.berth_gap m n ne
  have := A.s.slack_gap
  unfold leftX rightX
  omega

theorem support_only (m : i ∈ A.objects) (col : P.inColumn i x)
    (frame : f ∈ A.stock.F) (bar : g < 10)
    (lo : A.edgeX f g-A.s.slack ≤ x) (hi : x ≤ A.edgeX f (g+1)+A.s.slack) :
    f = P.host i ∧ P.fromBar i ≤ g ∧ g < P.toBar i := by
  obtain ⟨l,r⟩ := P.in_berth m col
  have z := A.s.slack_gap
  have t := P.host_frame m
  have eq : f = P.host i := by
    have a := P.berth_bounds m
    have b : 0 < A.s.unitZ := A.fixed.scale.pos
    rcases lt_trichotomy f (P.host i) with u|u|u
    · have := A.frame_gap u (A.frame_iff.mp t).le
      have := A.edge_inc frame (show g+1 ≤ 10 by omega)
      omega
    · exact u
    have := A.frame_gap u (A.frame_iff.mp frame).le
    have := A.edge_inc frame (show 0 ≤ g by omega)
    omega
  subst f
  unfold berthL at l
  unfold berthR at r
  refine ⟨rfl,?_,?_⟩
  · by_contra! h
    have := A.edge_inc frame (show g+1 ≤ P.fromBar i by omega)
    omega
  by_contra! h
  have := A.edge_inc frame h
  omega

end Instance.Assignment
end SquareHP.Rails
