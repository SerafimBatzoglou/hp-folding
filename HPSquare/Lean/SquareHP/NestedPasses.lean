module

public import SquareHP.PassRegions

/-! Distinct pass regions are disjoint, regardless of horizontal
    visit order. The occupied object sites belong to the visit pass.
    Even the deepest permitted dip is above the frame train. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
variable {A : Instance} (P : A.Assignment) {i j t u r : ℕ} {p : Site}

theorem unique_column (m : i ∈ A.objects) (n : j ∈ A.objects)
    (a : P.inColumn i p.1) (b : P.inColumn j p.1) : i = j := by
  by_contra ne
  have := P.column_gap m n ne
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold inColumn at a b
  omega

theorem from_column (m : i ∈ A.objects) (col : P.inColumn i p.1)
    (a : p.2 ≤ A.s.passY t+A.s.slack) (d : P.alongPass i t p) : P.PassRegion t p := by
  refine ⟨a,?_,fun w => (w i m col).elim⟩
  intro j n b
  rwa [← P.unique_column m n col b]

theorem in_visit (m : i ∈ A.objects) (v : P.visitSpace i p)
    (top : p.2 ≤ A.s.passY (A.s.visitAt i)+A.s.slack) : P.PassRegion (A.s.visitAt i) p :=
  P.from_column m (P.visit_inside v) top ⟨.inr (.inr ⟨rfl,v⟩),by intro h; omega⟩

theorem top_pass (m : i ∈ A.objects) (hit : P.topRegion i p) :
    P.PassRegion (A.s.visitAt i) p := by
  have := A.s.pass_position (A.visit_bound m)
  have := A.s.slack_gap
  have := P.upper_range m hit
  exact P.in_visit m (P.visit_includes hit) (by omega)

theorem pass_separate (h : A.s.isPass t) (ord : t < u)
    (a : P.PassRegion t p) (b : P.PassRegion u p) : False := by
  have := A.s.pass_apart ord
  have := a.upper
  have low : p.2 < A.s.passY u-A.s.slack := by omega
  by_cases has : ∃ i ∈ A.objects, P.inColumn i p.1
  · obtain ⟨i,m,c⟩ := has
    have d := (a.within i m c).2
    rcases (b.within i m c).1 with hi|⟨v,w⟩|⟨v,w⟩
    · omega
    · obtain ⟨inside,above⟩ := P.inner_dip ord w
      exact not_le.mpr above (d (by omega) inside)
    obtain ⟨inside,above⟩ := P.inner_visit h w
    exact not_le.mpr above (d (by omega) inside)
  exact not_le.mpr low (b.outside (fun i m c => has ⟨i,m,c⟩))

theorem pass_train (h : A.s.isPass t) (a : P.PassRegion t p) (hr : r ≤ 4)
    (b : A.trainSites r p) : False := by
  have := (A.train_room hr b).2.2.2
  have e := A.s.pass_position h
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  have := A.s.slack_gap
  by_cases has : ∃ i ∈ A.objects, P.inColumn i p.1
  · obtain ⟨i,m,c⟩ := has
    have := P.train_under m hr b c
    have := A.s.lift_range h
    rcases (a.within i m c).1 with hi|⟨_,w⟩|⟨_,w⟩
    · omega
    · unfold dip dipY at w
      omega
    unfold visitSpace at w
    omega
  have := a.outside (fun i m c => has ⟨i,m,c⟩)
  omega

end SquareHP.Rails.Instance.Assignment
