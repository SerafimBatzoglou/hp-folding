module

public import SquareHP.TopAssembly

/-! One self-avoiding five-lane trace across all top objects on the
    original clock. There is no input assumption on the permutation,
    the existence of a matching, or a previously constructed drawing. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {c : Costs}

structure TopRow (c n : Costs) (L R : Regions) : Prop where
  read : Spelled (A.plan.timer 10) P.sacrificed (A.markIn A.s.m) (A.endAt A.lastObj)
    (P.startPort A.s.m) (P.endPort A.lastObj) R
  inside : Inside R P.topArea
  enter : Bundle (westPort (P.colR A.s.m) (A.homeY A.s.m)) (P.startPort A.s.m) n L
  paid : ∀ r, r ≤ 4 → c r+n r = A.s.J.toNat
  first : Touch L R (P.startPort A.s.m)
  last : Touch R (P.exitSites A.lastObj) (P.endPort A.lastObj)
  apart : Apart L (P.exitSites A.lastObj)
  room : ∀ r, r ≤ 4 → ∀ p, L r p → P.atVisit A.s.m p ∧ P.colL A.s.m < p.1 ∧
    (p.1 = P.colR A.s.m → p = westPort (P.colR A.s.m) (A.homeY A.s.m) r)

theorem top_row (b : A.Small c 8000) : ∃ n L R, P.TopRow c n L R := by
  obtain ⟨V⟩ := P.visit_list b
  obtain ⟨R,d,u⟩ := V.assembled
  have f := A.first_object
  have k := V.paths _ f
  refine ⟨_,_,R,d,V.inside u,k.enter,?_,V.head_touch u,V.tail_touch u,
    V.across_visit f A.last_object,?_⟩
  · intro r h
    have w := k.paid r h
    rwa [priorCost,ite_eq_left rfl] at w
  intro r h p a
  exact ⟨V.arrival_visit f r h p a,(k.parts.left r h p a).2⟩

theorem area_train {r : ℕ} {p : Site} (a : P.topArea p) (hr : r ≤ 4)
    (u : A.trainSites r p) : False := by
  rcases a with ⟨i,m,d,_⟩|⟨i,_,_,d⟩
  · exact P.pass_train (A.visit_bound m) d.1 hr u
  exact P.shuttle_train d hr u

theorem all_visits :
    ∃ R, Spelled (A.plan.timer 10) P.sacrificed (A.markIn A.s.m) (A.endAt A.lastObj)
      (P.startPort A.s.m) (P.endPort A.lastObj) R ∧ Inside R P.topArea ∧ Apart R A.trainSites := by
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have := A.length_floor
  have b : A.Small (fun _ => 0) 8000 := by
    intro _ _
    exact ⟨rfl,by dsimp only; omega⟩
  obtain ⟨_,_,R,h⟩ := P.top_row b
  exact ⟨R,h.read,h.inside,fun r t _ v p a => P.area_train (h.inside r t p a) v⟩

end SquareHP.Rails.Instance.Assignment
