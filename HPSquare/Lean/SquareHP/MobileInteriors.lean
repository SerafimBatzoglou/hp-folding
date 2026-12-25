module

public import SquareHP.TopBounds

/-! Disjointness of the complete straight portions, for all possible
    slot permutations and all times on all lanes. No perfect matching
    or global routing assumption is used here. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
variable {A : Instance} (P : A.Assignment) {i j r t : ℕ} {p : Site}

theorem upper_column (hit : P.topRegion i p) : P.inColumn i p.1 := by
  have := A.s.slack_gap
  unfold topRegion at hit
  unfold inColumn
  omega

theorem upper_range (m : i ∈ A.objects) (hit : P.topRegion i p) :
    800*A.s.unitZ < p.1 ∧ p.1 < 801*A.s.unitZ+A.stock.total ∧
      73*A.s.unitZ < p.2 ∧ 2*p.2 < 200*A.s.unitZ-A.s.lambdaZ := by
  have g := P.in_berth m (P.upper_column hit)
  have f := P.host_frame m
  have := P.berth_bounds m
  have := A.frame_stop f
  have := A.frame_limits f
  have := A.s.slack_gap
  have := P.levels i
  have z : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  unfold topRegion at hit
  omega

theorem independent_tops (m : i ∈ A.objects) (n : j ∈ A.objects) (ne : i ≠ j)
    (u : P.topRegion i p) (v : P.topRegion j p) : False := by
  have a := P.upper_column u
  have b := P.upper_column v
  have := P.column_gap m n ne
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold inColumn at a b
  omega

theorem train_separate (m : i ∈ A.objects) (hr : r ≤ 4)
    (a : A.trainSites r p) (b : P.topRegion i p) : False := by
  have := P.train_under m hr a (P.upper_column b)
  have := A.s.slack_gap
  unfold topRegion at b
  omega

theorem top_separate (m : i ∈ A.objects) (n : j ∈ A.objects) (hr : r ≤ 4) (ht : t ≤ 4)
    (a : P.topSites i r p) (b : P.topSites j t p) : i = j ∧ r = t := by
  by_cases eq : i = j
  · subst j
    exact ⟨rfl,(P.mounted m).exclusive r hr t ht p a b⟩
  exact (P.independent_tops m n eq (P.top_room m hr a) (P.top_room n ht b)).elim

end SquareHP.Rails.Instance.Assignment
