module
public import TriAPX.HubBridges

/-! The initial lead, both turned frame units and both bridges
form one simple prefix ending at the third unit's entry port. -/
@[expose] public section
namespace TriAPX.Hub.Wing
variable {H : Hub} (A B : Wing H)

theorem join_first : H.lead.Meets A.first := by
  refine ⟨H.lead_ends.2.trans A.first_ends.1.symm,?_⟩
  intro z l a
  obtain ⟨x,_,u,_⟩ := H.lead_sites l
  rw [H.lead_ends.2]
  exact Prod.ext x (le_antisymm u (A.first_sites a).2.1)

def head := H.lead.append A.first A.join_first

theorem join_north : A.head.Meets H.north := by
  unfold head
  refine ⟨by rw [Route.append_finish,A.first_ends.2,H.north_ends.1],?_⟩
  intro z a n
  rw [Route.append_finish]
  rw [Route.append_visits] at a
  obtain ⟨_,u,_,r⟩ := H.north_sites n
  have := H.pos
  rcases a with a|a
  · have := (H.lead_sites a).1; omega
  rcases (A.first_sites a).2.2 r.le with s|s
  · rw [s,A.first_ends.1] at u
    simp only at u
    omega
  exact s

def across := A.head.append H.north A.join_north

theorem join_south : B.second.Meets H.south := by
  refine ⟨B.second_ends.2.trans H.south_ends.1.symm,?_⟩
  intro z b s
  obtain ⟨_,u,r⟩ := H.south_sites s
  rcases (B.second_sites b).2.2 r.le with v|v
  · rw [v,B.second_ends.1] at u
    simp only at u
    have := H.pos
    omega
  exact v

def onward := B.second.append H.south B.join_south

theorem join_wings : A.across.Meets B.onward := by
  unfold across onward
  refine ⟨by rw [Route.append_finish,Route.append_start,H.north_ends.2,B.second_ends.1],?_⟩
  intro z a b
  rw [Route.append_finish]
  rw [Route.append_visits,head,Route.append_visits] at a
  rw [Route.append_visits] at b
  have := H.pos
  have := H.gap
  rcases a with (l|f)|n
  · have := (H.lead_sites l).1
    rcases b with b|b
    · have := (B.second_sites b).1; omega
    have := (H.south_sites b).1; omega
  · have := (A.first_sites f).1
    rcases b with b|b
    · have := (B.second_sites b).1; omega
    have := (H.south_sites b).1; omega
  obtain ⟨_,_,u,r⟩ := H.north_sites n
  rcases b with b|b
  · rcases (B.second_sites b).2.2 r.le with v|v
    · rw [H.north_ends.2,v,B.second_ends.1]
    rw [v,B.second_ends.2] at u
    simp only at u
    omega
  have := (H.south_sites b).2.1
  omega

def approach := A.across.append B.onward (A.join_wings B)

theorem endpoints :
    (A.approach B).start = (H.K,1) ∧ (A.approach B).finish = (-H.e,-H.K) := by
  rw [approach,Route.append_start,Route.append_finish,across,Route.append_start,
    head,Route.append_start,onward,Route.append_finish]
  exact ⟨H.lead_ends.1,H.south_ends.2⟩

theorem duration :
    (A.approach B).len = H.K-H.e-1 + A.path.len + 2*(H.K-H.e) +
      B.path.len + 2*(H.K-H.e) := by
  change H.K-H.e-1 + A.path.len + 2*(H.K-H.e) + (B.path.len + 2*(H.K-H.e)) = _
  omega

theorem pieces (z : Site) :
    (A.approach B).visits z ↔
    ((H.lead.visits z ∨ A.first.visits z) ∨ H.north.visits z) ∨
      B.second.visits z ∨ H.south.visits z := by
  simp only [approach,across,head,onward,Route.append_visits]

end TriAPX.Hub.Wing
