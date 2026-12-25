module

public import SquareHP.ShuttleZone

/-! Distinct shuttles are disjoint. Consecutive shuttles have one
    pass in common but use opposite sides of its visit column. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
variable {A : Instance} (P : A.Assignment) {i j t u r : ℕ} {p : Site}

theorem same_pass (a : A.s.isPass t) (b : A.s.isPass u)
    (x : P.PassRegion t p) (y : P.PassRegion u p) : t = u := by
  rcases lt_trichotomy t u with h|h|h
  · exact (P.pass_separate a h x y).elim
  · exact h
  exact (P.pass_separate b h y x).elim

theorem road_separate (m : i ∈ A.objects) (n : j ∈ A.objects) (lt : i < j)
    (x : P.onRoad i p) (y : P.onRoad j p) : False := by
  obtain ⟨t,a,b,_,c,_,d⟩ := x
  obtain ⟨u,e,f,g,_,h,_⟩ := y
  have q := P.same_pass a e b f
  subst u
  rcases (show i+1 ≤ j from lt).eq_or_lt with eq|w
  · subst j
    have r := le_antisymm c g
    exact (P.col_order n).not_ge ((d r).trans (h r))
  have u := (A.object_iff.mp m).1
  exact (A.s.visit_order (show A.s.m ≤ i+1 by omega) w).not_ge (g.trans c)

private theorem disjoint_levels {a b y : ℤ} (lt : a+10 < b)
    (lo : y ≤ a+2) (hi : b-2 ≤ y) : False := by omega

theorem shuttle_separate (m : i ∈ A.objects) (n : j ∈ A.objects) (lt : i < j)
    (x : P.shuttleZone i p) (y : P.shuttleZone j p) : False := by
  have k := (A.object_iff.mp m).1
  have w : A.away i < A.s.visitAt j := by unfold Instance.away Size.visitAt; omega
  have v : A.s.visitAt (i+1) < A.away j := by unfold Instance.away Size.visitAt; omega
  have l : A.awayY i+10 < A.homeY j := A.s.pass_rise w
  have r : A.homeY (i+1)+10 < A.awayY j := A.s.pass_rise v
  have g := A.gates.1
  rcases x with a|a|a <;> rcases y with b|b|b
  · exact disjoint_levels l a.2.2.2 b.2.2.1
  · exact b.1.not_gt a.2.1
  · exact g.not_ge (b.1.le.trans a.2.1.le)
  · exact a.1.not_gt b.2.1
  · exact P.road_separate m n lt a.2.2 b.2.2
  · exact a.2.1.not_gt b.1
  · exact g.not_ge (a.1.le.trans b.2.1.le)
  · exact b.2.1.not_gt a.1
  exact disjoint_levels r a.2.2.2 b.2.2.1

theorem shuttle_train (x : P.shuttleZone i p) (hr : r ≤ 4) (y : A.trainSites r p) : False := by
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have w := A.train_room hr y
  rcases x with a|a|a
  · unfold Instance.gateL at a
    omega
  · obtain ⟨t,h,b,_⟩ := a.2.2
    exact P.pass_train h b hr y
  unfold Instance.gateR at a
  omega

theorem shuttle_visit (m : i ∈ A.objects) (n : j ∈ A.objects)
    (x : P.shuttleZone i p) (y : P.PassRegion (A.s.visitAt j) p)
    (a : P.colL j < p.1) (b : p.1 < P.colR j) : False := by
  have g := P.between_gates n
  rcases x with w|w|w
  · exact (g.1.trans a.le).not_gt w.2.1
  · obtain ⟨t,h,s,l,k,d,e⟩ := w.2.2
    have q := P.same_pass h (A.visit_bound n) s y
    subst t
    have := (A.object_iff.mp m).1
    have := (A.object_iff.mp n).1
    have both : j = i ∨ j = i+1 := by unfold Size.visitAt at l k; omega
    rcases both with rfl|rfl
    · exact a.not_ge (d rfl)
    exact b.not_ge (e rfl)
  exact (b.le.trans g.2).not_gt w.1

theorem shuttle_top (m : i ∈ A.objects) (n : j ∈ A.objects) (x : P.shuttleZone i p)
    (y : P.topRegion j p) : False := by
  apply P.shuttle_visit m n x (P.top_pass n y)
  all_goals
    have := A.s.slack_gap
    unfold topRegion at y
    simp only [colL,colR]
    omega

end SquareHP.Rails.Instance.Assignment
