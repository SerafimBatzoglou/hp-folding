module

public import SquareHP.Shuttle

/-! Split points by their abscissa. On the closed strip between
    the two gates every point has a pass number. On a gate line the
    pinned endpoints also obey this rule. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i r t : ℕ} {p : Site}

def onRoad (i : ℕ) (p : Site) :=
  ∃ t, A.s.isPass t ∧ P.PassRegion t p ∧ A.s.visitAt i ≤ t ∧ t ≤ A.s.visitAt (i+1) ∧
    (t = A.s.visitAt i → p.1 ≤ P.colL i) ∧ (t = A.s.visitAt (i+1) → P.colR (i+1) ≤ p.1)

def shuttleZone (i : ℕ) (p : Site) :=
  (A.turnL-2 ≤ p.1 ∧ p.1 < A.gateL ∧ A.homeY i-2 ≤ p.2 ∧ p.2 ≤ A.awayY i+2) ∨
  (A.gateL ≤ p.1 ∧ p.1 ≤ A.gateR ∧ P.onRoad i p) ∨
  (A.gateR < p.1 ∧ p.1 ≤ A.turnR+2 ∧ A.awayY i-2 ≤ p.2 ∧ p.2 ≤ A.homeY (i+1)+2)

theorem at_gate (h : A.s.isPass t) (w : p.1 = A.gateL ∨ p.1 = A.gateR)
    (lo : A.s.passY t-2 ≤ p.2) (hi : p.2 ≤ A.s.passY t+2) : P.PassRegion t p := by
  have := A.s.big
  have := A.s.slack_lower
  apply P.high_run (by omega) (by omega)
  intro j m _ c
  have := P.gate_room m
  have d := P.dip_shape m h
  have := d.enter
  have := d.exit
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold coreDip at c
  omega

theorem between_gates (m : i ∈ A.objects) :
    A.gateL ≤ P.colL i ∧ P.colR i ≤ A.gateR := by
  have l := P.gate_room m
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  omega

theorem gate_east {x : ℤ} (h : A.s.isPass t) (g : x = A.gateL ∨ x = A.gateR)
    (hr : r ≤ 4) : P.PassRegion t (eastPort x (A.s.passY t) r) := by
  apply P.at_gate h g
  all_goals dsimp only [eastPort]; omega

theorem gate_west {x : ℤ} (h : A.s.isPass t) (g : x = A.gateL ∨ x = A.gateR)
    (hr : r ≤ 4) : P.PassRegion t (westPort x (A.s.passY t) r) := by
  apply P.at_gate h g
  all_goals dsimp only [westPort]; omega

theorem road_start (m : i ∈ A.objects) (u : P.PassRegion (A.s.visitAt i) p)
    (w : p.1 ≤ P.colL i) : P.onRoad i p := by
  have l := A.s.visit_order (A.object_iff.mp m).1 (Nat.lt_succ_self i)
  exact ⟨_,A.visit_bound m,u,le_rfl,l.le,fun _ => w,fun h => (l.ne h).elim⟩

theorem road_middle (m : i ∈ A.objects) (u : P.PassRegion (A.away i) p) : P.onRoad i p := by
  obtain ⟨mid,_,v,_,_⟩ := A.pass_pair m
  have l : A.s.visitAt i < A.away i := Nat.lt_succ_self _
  have r : A.away i < A.s.visitAt (i+1) := by rw [v]; exact Nat.lt_succ_self _
  exact ⟨_,mid,u,l.le,r.le,fun h => (l.ne h.symm).elim,fun h => (r.ne h).elim⟩

theorem road_end (m : i ∈ A.objects) (n : i+1 ∈ A.objects)
    (u : P.PassRegion (A.s.visitAt (i+1)) p) (w : P.colR (i+1) ≤ p.1) : P.onRoad i p := by
  have l := A.s.visit_order (A.object_iff.mp m).1 (Nat.lt_succ_self i)
  exact ⟨_,A.visit_bound n,u,l.le,le_rfl,fun h => (l.ne h.symm).elim,fun _ => w⟩

theorem ShuttleRoom.zone {S T U : Regions} (path : P.ShuttleRoom i S T U)
    (m : i ∈ A.objects) (n : i+1 ∈ A.objects) (hr : r ≤ 4) (a : throughSites S T U r p) :
    P.shuttleZone i p := by
  have mid := (A.pass_pair m).1
  have g := A.gates.1.le
  have l := P.between_gates m
  have b := P.between_gates n
  rcases a with (s|s)|s
  · obtain ⟨u,w,k,_,_⟩ := path.start r hr p s
    exact .inr (.inl ⟨w,k.trans ((P.col_order m).le.trans l.2),P.road_start m u k⟩)
  · rcases path.loop.room r hr p s with q|q|q
    · rcases q.2.1.eq_or_lt with x|x
      · refine .inr (.inl ⟨x.ge,x.le.trans g,?_⟩)
        rcases q.2.2.2.2 x with e|e
        · exact P.road_start m (e.symm ▸ P.gate_west (A.visit_bound m) (.inl rfl) hr) (x.le.trans l.1)
        exact P.road_middle m (e.symm ▸ P.gate_east mid (.inl rfl) hr)
      exact .inl ⟨q.1,x,q.2.2.1,q.2.2.2.1⟩
    · exact .inr (.inl ⟨q.1,q.2.1,P.road_middle m q.2.2.1⟩)
    rcases q.1.eq_or_lt with x|x
    · refine .inr (.inl ⟨g.trans x.le,x.ge,?_⟩)
      rcases q.2.2.2.2 x.symm with e|e
      · exact P.road_middle m (e.symm ▸ P.gate_east mid (.inr rfl) hr)
      exact P.road_end m n (e.symm ▸ P.gate_west (A.visit_bound n) (.inr rfl) hr) (b.2.trans x.le)
    exact .inr (.inr ⟨x,q.2.1,q.2.2.1,q.2.2.2.1⟩)
  obtain ⟨u,w,k,_,_⟩ := path.finish r hr p s
  exact .inr (.inl ⟨(b.1.trans (P.col_order n).le).trans w,k,P.road_end m n u w⟩)

end SquareHP.Rails.Instance.Assignment
