module

public import SquareHP.NestedPasses

/-! The offset lanes and bends fit in the allowed pass regions.
    Supply intervals with U of tolerance around the three legs of
    every earlier dip and a separate test for the upper runs. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
variable {A : Instance} (P : A.Assignment) {i t : ℕ} {p : Site}

theorem high_run (lo : A.s.passY t-A.s.slack ≤ p.2) (hi : p.2 ≤ A.s.passY t+A.s.slack)
    (free : ∀ i ∈ A.objects, t < A.s.visitAt i → ¬P.coreDip i t p.1) :
    P.PassRegion t p := by
  refine ⟨hi,fun i m _ => ⟨.inl lo,?_⟩,fun _ => lo⟩
  exact fun h hit => (free i m h hit).elim

theorem dip_run (m : i ∈ A.objects) (h : A.s.isPass t) (early : t < A.s.visitAt i)
    (w : P.dip i t p) (hi : p.2 ≤ A.s.passY t+A.s.slack)
    (leg : p.1 ≤ P.dipL i t+A.s.slack ∨ P.dipR i t-A.s.slack ≤ p.1 ∨
      p.2 ≤ P.dipY i t+A.s.slack) : P.PassRegion t p := by
  refine P.from_column m (P.dip_inside h w) hi ⟨.inr (.inl ⟨early,w⟩),?_⟩
  intro _ c
  unfold coreDip at c
  omega

theorem visit_run (m : i ∈ A.objects)
    (left : P.visitL i-A.s.lambdaZ/16 ≤ p.1)
    (right : p.1 ≤ P.visitR i+A.s.lambdaZ/16)
    (lo : P.level i-A.s.slack ≤ p.2)
    (hi : p.2 ≤ A.s.passY (A.s.visitAt i)+A.s.slack) :
    P.PassRegion (A.s.visitAt i) p := by
  have := (P.levels i).2.2.2.2.2
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold level at lo
  exact P.in_visit m ⟨left,right,by omega⟩ hi

theorem room_across (m : i ∈ A.objects) :
    P.leftX i+100*A.s.unitZ ≤ P.rightX i := by
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  rw [P.top_width m]
  rcases Finset.mem_union.mp m with h|h
  · obtain ⟨a,b⟩ := P.token_data h
    have lab : Strip.Label A.s.unitZ (A.stock.code (P.label i)) := A.numeric (P.destination h)
    rw [a,b,Strip.token_width lab]
    have := lab.lower
    omega
  obtain ⟨a,b⟩ := P.cover_data h
  have w : Strip.extent (Strip.coverRad A.s.unitZ) 30 = 510*A.s.unitZ := Strip.cover_width A.fixed.scale
  rw [a,b,w]
  omega

theorem dip_size (m : i ∈ A.objects) (h : A.s.isPass t) :
    P.dipL i t + 100*A.s.unitZ < P.dipR i t ∧
      P.dipY i t + 7*A.s.unitZ < A.s.passY t := by
  have := P.room_across m
  have bound := P.levels i
  have := A.s.lift_range h
  have := A.s.slack_gap
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  unfold level at bound
  unfold dipL dipR dipY Size.passY
  omega

end SquareHP.Rails.Instance.Assignment
