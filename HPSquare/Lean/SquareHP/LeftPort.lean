module

public import SquareHP.RiseRoute

/-! The lower left path starts exactly on the mobile port and
    reaches the train on its axis. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def leftZone (r : ℕ) (p : Site) :=
  0 ≤ p.1 ∧ p.1 ≤ A.trainW ∧ A.portY-2 ≤ p.2 ∧ p.2 ≤ A.s.frameY+2 ∧
    (p.1 = 0 → p = eastPort 0 A.portY r) ∧
    (A.gateL ≤ p.1 → p.2 = A.s.frameY+((r:ℤ)-2))

theorem left_port (E : Finset ℕ) :
    ∃ S, Spelled (A.plan.timer 10) E (A.s.guards/2) A.trainStart
      (eastPort 0 A.portY) (eastPort A.trainW A.s.frameY) S ∧
    ∀ r, r ≤ 4 → ∀ p, S r p → A.leftZone r p := by
  obtain ⟨S,t,w⟩ := A.rise_route E
  have a := A.leading_line E A.portY
  have mono (r : ℕ) (_ : r ≤ 4) := (A.plan.timer_mono 10 r).monotone
  have touch : Touch (eastLine 0 3422 A.portY) S (eastPort 3422 A.portY) := by
    apply (a.paths mono).last_touch
    intro r i s j p b c
    have q := w s j p c
    exact q.2.2.2.2.1 (le_antisymm b.2.2 q.1)
  refine ⟨_,a.join t mono touch,?_⟩
  intro r i p b
  rcases b with b|b
  · have := A.levels_room
    have := A.end_scale
    simp only [eastLine,horiz,portY] at b
    simp only [leftZone,trainW,gateL,portY,eastPort,Prod.ext_iff]
    omega
  obtain ⟨l,h,y,z,_,g⟩ := w r i p b
  exact ⟨by omega,h,y,z,fun e => by omega,g⟩

end SquareHP.Rails.Instance
