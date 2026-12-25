module

public import SquareHP.ReadFirst

/-! Unconditional trace from the first frame's first H to the last
    object's last H, retaining the exit seam for the final movement. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment)

def middleRoom (r : ℕ) (p : Site) :=
  A.trainSites r p ∨ P.fromTrain r p ∨
    (P.atVisit A.s.m p ∧ P.colL A.s.m < p.1) ∨ P.topArea p

structure MobileMiddle (S : Regions) : Prop where
  read : Spelled (A.plan.timer 10) P.sacrificed A.trainStart (A.endAt A.lastObj)
    (eastPort A.trainW A.s.frameY) (P.endPort A.lastObj) S
  room : ∀ r, r ≤ 4 → ∀ p, S r p → P.middleRoom r p
  exit : Touch S (P.exitSites A.lastObj) (P.endPort A.lastObj)

theorem mobile_middle : ∃ S, P.MobileMiddle S := by
  obtain ⟨U,f⟩ := P.first_route
  obtain ⟨n,L,R,g⟩ := P.top_row P.first_small
  have mono (r : ℕ) (_ : r ≤ 4) := (A.plan.timer_mono 10 r).monotone
  have upper := (FirstRoute.read P f g).join g.read mono (FirstRoute.join_row P f g)
  have full := (A.train_spelled P.sacrificed).join upper mono (FirstRoute.before P f g)
  refine ⟨_,full,?_,FirstRoute.after P f g⟩
  intro r h p a
  rcases a with a|((a|a)|a)
  · exact .inl a
  · exact .inr (.inl (f.room r h p a))
  · have t := g.room r h p a
    exact .inr (.inr (.inl ⟨t.1,t.2.1⟩))
  exact .inr (.inr (.inr (g.inside r h p a)))

end SquareHP.Rails.Instance.Assignment
