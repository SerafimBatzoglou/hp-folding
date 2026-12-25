module

public import SquareHP.DropRoute

/-! Five complete mobile lanes with the clock of the generated word,
    from the left guard-link endpoint to the right guard-link endpoint. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def mobileRoom (r : ℕ) (p : Site) :=
  0 ≤ p.1 ∧ p.1 ≤ A.mobileW ∧ 0 < p.2 ∧ p.2 < 100*A.s.unitZ ∧
    (p.1 = 0 → p = eastPort 0 A.portY r) ∧
    (p.1 = A.mobileW → p = eastPort A.mobileW A.portY r)

theorem right_limit : A.turnR+2 < A.mobileW ∧ A.gateR < A.mobileW := by
  have := A.drop_limits
  omega

namespace Assignment
variable {A} (P : A.Assignment) {r s : ℕ} {p : Site}

structure Mobile (S : Regions) : Prop where
  read : Spelled (A.plan.timer 10) P.sacrificed (A.s.guards/2) (A.plan.finish 10)
    (eastPort 0 A.portY) (eastPort A.mobileW A.portY) S
  room : ∀ r, r ≤ 4 → ∀ p, S r p → A.mobileRoom r p

theorem left_clear (i : r ≤ 4) (a : P.leftRoom r p) (b : A.rightZone A.mobileW s p) :
    False := by
  have w := P.before_left i a
  exact (w.2.2.2.2.1 b.1).not_ge (b.2.2.2.2.1 w.2.1)

theorem mobile_room (i : r ≤ 4)
    (v : P.leftRoom r p ∨ P.finalPrefix r p ∨ A.rightZone A.mobileW r p) : A.mobileRoom r p := by
  rcases v with a|a|a
  · obtain ⟨l,u,b,c,_,e⟩ := P.before_left i a
    have w := u.trans_lt A.right_limit.1
    exact ⟨l,w.le,b,c,e,fun eq => (w.ne eq).elim⟩
  · obtain ⟨l,u,b,c,_⟩ := P.prefix_room i a
    have w := u.trans_lt A.right_limit.2
    have := A.levels_room
    exact ⟨l.le,w.le,by omega,c,fun e => (l.ne e.symm).elim,fun e => (w.ne e).elim⟩
  obtain ⟨l,u,b,c,_,e⟩ := a
  have w := A.descent_space.1.trans_le l
  exact ⟨w.le,u,b,c,fun eq => (w.ne eq.symm).elim,e⟩

theorem mobile : ∃ S, P.Mobile S := by
  obtain ⟨L,f⟩ := P.mobile_left
  obtain ⟨R,t,g⟩ := P.right_port
  have seam : Touch L R (P.endPort A.lastObj) := by
    intro r i s j p a b
    rcases g s j p b with d|d
    · exact MobileLeft.prefix P f r i s j p a d
    exact (P.left_clear i (f.room r i p a) d).elim
  refine ⟨_,f.read.join t (fun r _ => (A.plan.timer_mono 10 r).monotone) seam,?_⟩
  intro r i p a
  exact P.mobile_room i (Or.imp (f.room r i p) (g r i p) a)

end Assignment
end SquareHP.Rails.Instance
