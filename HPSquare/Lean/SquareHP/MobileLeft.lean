module

public import SquareHP.LeftPort

/-! Join the mobile port to the continuous five-lane trace through
    the last visit. Only the last departure remains to be attached. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {r s : ℕ} {p : Site}

theorem middle_low (a : P.middleRoom s p) (h : p.2 ≤ A.s.frameY+2) (x : p.1 ≤ A.trainW) :
    A.trainSites s p := by
  have := A.levels_room
  have := A.train_extent
  have low {i : ℕ} (m : i ∈ A.objects) (u : P.PassRegion (A.s.visitAt i) p) : False := by
    have := P.pass_bounds (A.visit_bound m) u
    omega
  rcases a with a|a|a|a
  · exact a
  · rcases a with a|a|a
    · have : A.trainE ≤ p.1 := a.2.1
      omega
    · have := a.1
      omega
    exact (low A.first_object a.1.1).elim
  · exact (low A.first_object a.1.1).elim
  rcases a with ⟨i,m,b,_⟩|⟨i,m,_,b⟩
  · exact (low m b.1).elim
  have := P.above_train_axis m b
  omega

theorem rise_train (hr : r ≤ 4) (hs : s ≤ 4) (a : A.leftZone r p) (b : P.middleRoom s p) :
    r = s ∧ p = eastPort A.trainW A.s.frameY r := by
  have t := P.middle_low b a.2.2.2.1 a.2.1
  have x := (A.train_room hs t).1
  have z := A.levels_room
  have y := a.2.2.2.2.2 (by unfold gateL; omega)
  obtain ⟨e,f⟩ := A.train_axial hr hs t false a.2.1 y
  exact ⟨e,f.trans (A.train_ports r).1⟩

def leftRoom (r : ℕ) (p : Site) := A.leftZone r p ∨ P.middleRoom r p

structure MobileLeft (S : Regions) : Prop where
  read : Spelled (A.plan.timer 10) P.sacrificed (A.s.guards/2) (A.endAt A.lastObj)
    (eastPort 0 A.portY) (P.endPort A.lastObj) S
  room : ∀ r, r ≤ 4 → ∀ p, S r p → P.leftRoom r p
  exit : Touch S (P.exitSites A.lastObj) (P.endPort A.lastObj)

theorem mobile_left : ∃ S, P.MobileLeft S := by
  obtain ⟨S,u,w⟩ := A.left_port P.sacrificed
  obtain ⟨T,v⟩ := P.mobile_middle
  have seam : Touch S T (eastPort A.trainW A.s.frameY) :=
    fun r i s j p a b => P.rise_train i j (w r i p a) (v.room s j p b)
  have d : Apart S (P.exitSites A.lastObj) := by
    intro r i s j p a b
    have := (w r i p a).2.2.2.1
    have t := (P.exit_visit A.last_object s j p b).1
    have := P.pass_bounds (A.visit_bound A.last_object) t
    have := A.levels_room
    omega
  refine ⟨_,u.join v.read (fun r _ => (A.plan.timer_mono 10 r).monotone) seam,?_,v.exit.prepend d⟩
  intro r i p b
  exact Or.imp (w r i p) (v.room r i p) b

end SquareHP.Rails.Instance.Assignment
