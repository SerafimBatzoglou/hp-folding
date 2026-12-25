module

public import SquareHP.VisitCoordinates

/-! Fit the actual pieces into the local conditions and the entire
    visit footprint into the region on its assigned odd pass. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i r : ℕ} {p : Site}

def numbered (i : ℕ) := A.markSites i (P.visitR i) (96*A.s.unitZ)
def numberPos (i : ℕ) := A.markTable i (P.visitR i) (96*A.s.unitZ)

theorem visit_marks (m : i ∈ A.objects) : (P.visitBox i).Marked (P.numbered i) := by
  have q := A.south_marks i (P.visitR i) (96*A.s.unitZ)
  have t := Strip.Inventory.small_mem m
  refine ⟨?_,?_,q.exclusive⟩
  · intro r j p a
    have := A.south_bounds t j a
    have := A.s.slack_gap
    simp only [Visit.markBox,Visit.lower,Visit.upper,visitBox]
    omega
  intro r j
  have e := (q.lane r j).ends (A.plan.marks_order 10 (A.start i)).le
    (A.plan.timer_mono 10 r).monotone
  rw [(A.mark_ends t _ _ _).1,(A.mark_ends t _ _ _).2] at e
  exact e

theorem visit_body (m : i ∈ A.objects) (hit : P.topRegion i p) : (P.visitBox i).body p := by
  have := A.s.slack_gap
  have := A.s.pass_position (A.visit_bound m)
  have := P.levels i
  unfold topRegion at hit
  simp only [Visit.body,visitBox,visitL,visitR,Instance.homeY]
  omega

private theorem body_bounds {g : Visit} (v : g.Valid) (a : g.body p) {u : ℤ} (l : 0 < u) :
    (g.V-g.d ≤ p.1 ∧ p.1 ≤ g.X+g.d ∧ g.floor ≤ p.2) ∧ p.2 ≤ g.Y+u := by
  unfold Visit.Valid at v
  unfold Visit.body at a
  omega

theorem footprint_pass (m : i ∈ A.objects) (a : (P.visitBox i).footprint p) :
    P.PassRegion (A.s.visitAt i) p := by
  have := A.s.big
  have := A.s.slack_lower
  have := A.s.slack_gap
  rcases a with a|a
  · simp only [Visit.interior,visitBox,Instance.homeY] at a
    rcases a with ⟨l,r,u,b,k|k⟩
    · exact P.from_column m ⟨l,r⟩ (by omega) ⟨.inl (by omega),by intro; omega⟩
    exact P.visit_run m k.1 k.2 (by omega) (by omega)
  have b := body_bounds (P.visit_valid m) a A.s.slack_gap.1
  exact P.in_visit m b.1 b.2

theorem visit_axial (m : i ∈ A.objects) (hr : r ≤ 4) {s : ℕ} (hs : s ≤ 4)
    (a : P.topSites i s p) (e : Bool)
    (x : if e then p.1 ≤ P.portW i else P.portE i ≤ p.1)
    (y : p.2 = P.level i-((r:ℤ)-2)) :
    r = s ∧ p = P.topTable i r (Size.Plan.portAt (P.topStart i) (P.topEnd i) e) := by
  obtain ⟨q,b,rfl⟩ := a
  have u : (P.topPlan i).axial 10 (P.topStart i) (P.topEnd i) e r q := by
    simp only [topMap,westbound,portE,portW] at x y
    unfold Size.Plan.axial
    cases e <;> simp only [Bool.false_eq_true,↓reduceIte] at x ⊢ <;> omega
  obtain ⟨w,g⟩ := (P.topPlan i).only_port (P.top_scaled i) Size.Plan.mobileBlock
    (P.top_ribbon m) (P.top_ranks i).le hr hs e u b
  exact ⟨w,congrArg (P.topMap i) g⟩

theorem visit_mounted (m : i ∈ A.objects) : (P.visitBox i).Mounted (P.topSites i) := by
  refine ⟨fun _ s _ u => P.visit_body m (P.top_room m s u),?_,?_⟩
  · intro r hr s hs p u x y
    obtain ⟨w,g⟩ := P.visit_axial m hr hs u false x y
    exact ⟨w,g.trans (P.top_ports i r).1⟩
  intro r hr s hs p u x y
  obtain ⟨w,g⟩ := P.visit_axial m hr hs u true x y
  exact ⟨w,g.trans (P.top_ports i r).2⟩

end SquareHP.Rails.Instance.Assignment
