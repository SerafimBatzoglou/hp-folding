module
public import TriAPX.FrontSuffix

/-! Exact time restriction on each of the three components of the
simple path. Include the ports at both ends of every restriction. -/
@[expose] public section
namespace TriAPX.Hub.Wing
variable {H : Hub} (A B : Wing H) (C : Crown H) {t : ℤ}

theorem first_read (l : 0 ≤ t) (u : t ≤ A.first.len) :
    (A.complete B C).atTime (H.lead.len+t) = A.first.atTime t := by
  have h : H.lead.len+t ≤ A.head.len := add_le_add_right u _
  have g : A.head.len ≤ A.across.len := le_add_of_nonneg_right H.north.nonneg
  have w : A.across.len ≤ (A.approach B).len := le_add_of_nonneg_right B.onward.nonneg
  rw [complete,Route.earlier _ _ _ (h.trans (g.trans w)),approach,
    Route.earlier _ _ _ (h.trans g),across,Route.earlier _ _ _ h,head,Route.later _ _ _ l]

theorem second_read (l : 0 ≤ t) (u : t ≤ B.second.len) :
    (A.complete B C).atTime (A.across.len+t) = B.second.atTime t := by
  have g : B.second.len ≤ B.onward.len := le_add_of_nonneg_right H.south.nonneg
  have h : A.across.len+t ≤ (A.approach B).len := add_le_add_right (u.trans g) _
  rw [complete,Route.earlier _ _ _ h,approach,Route.later _ _ _ l,onward,Route.earlier _ _ _ u]

theorem third_read (l : 0 ≤ t) :
    (A.complete B C).atTime ((A.approach B).len+t) = C.path.atTime t :=
  Route.later _ _ _ l

end TriAPX.Hub.Wing
