module

public import SquareHP.ShuttleClear

/-! The boundary points on an object's visit pass are exactly pinned:
    the only possible common sites are the appropriate lane endpoints. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i j r : ℕ} {p : Site}

theorem meet_visit (m : i ∈ A.objects) (n : j ∈ A.objects)
    (a : P.PassRegion (A.s.visitAt i) p) (b : P.PassRegion (A.s.visitAt j) p) : i = j := by
  have h := P.same_pass (A.visit_bound m) (A.visit_bound n) a b
  have := (A.object_iff.mp m).1
  have := (A.object_iff.mp n).1
  unfold Size.visitAt at h
  omega

theorem ShuttleRoom.ports {S T U : Regions} (path : P.ShuttleRoom i S T U)
    (m : i ∈ A.objects) (n : i+1 ∈ A.objects) (w : j ∈ A.objects)
    (hr : r ≤ 4) (a : throughSites S T U r p) (b : P.PassRegion (A.s.visitAt j) p)
    (l : P.colL j ≤ p.1) (h : p.1 ≤ P.colR j) :
    (j = i ∧ p = westPort (P.colL i) (A.homeY i) r) ∨
    (j = i+1 ∧ p = westPort (P.colR (i+1)) (A.homeY (i+1)) r) := by
  rcases a with (s|s)|s
  · obtain ⟨u,_,k,_,e⟩ := path.start r hr p s
    obtain rfl := P.meet_visit m w u b
    exact .inl ⟨rfl,e (le_antisymm k l)⟩
  · have z : 0 < A.s.unitZ := A.fixed.scale.pos
    have y := P.gate_room w
    have x : A.gateL < p.1 ∧ p.1 < A.gateR := by omega
    rcases path.loop.room r hr p s with q|q|q
    · exact (x.1.not_ge q.2.1).elim
    · obtain ⟨t,v,_⟩ := A.pass_pair m
      have eq := P.same_pass t (A.visit_bound w) q.2.2.1 b
      have := A.s.odd_visit j
      omega
    exact (x.2.not_ge q.1).elim
  obtain ⟨u,k,_,e,_⟩ := path.finish r hr p s
  have eq := P.meet_visit n w u b
  subst j
  exact .inr ⟨rfl,e (le_antisymm h k)⟩

end SquareHP.Rails.Instance.Assignment
