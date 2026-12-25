module

public import SquareHP.StraightRibbon

/-! Both entire rail interiors, arbitrary runs of groups, and the
    numbered portions of flexible blocks are straight intervals. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l j k : ℕ}

theorem rail_clear (h : Program.Block l) (rail : l ≠ 10) (a b : ℕ) : P.Clear l a b := by
  intro j _ _ _
  have := P.size.big
  unfold Program.Block at h
  unfold z movement
  rw [ite_eq_right rail,ite_eq_right rail]
  split_ifs <;> omega

theorem rail_ribbon (H : P.Scaled) (h : Program.Block l) (rail : l ≠ 10) :
    P.Draws l (P.size.guards/2) (P.finish l) := by
  apply P.straight_ribbon H h _ (P.rail_clear h rail _ _)
  rw [P.core_end rail]
  have := P.size.lower
  unfold anchor
  omega

theorem groups_clear (l : ℕ) (pay : ∀ i, j ≤ i → i < k →
    P.z l i + P.z l (i+1) + 2 ≤ P.movement l (i+1) false + P.movement l (i+1) true) :
    P.Clear l (P.startRank l j) (P.endRank l k) := by
  intro i _ left right
  apply pay
  · by_contra! bad
    have u := P.place_lt l (show 33+33*i < 29+33*j by omega)
    unfold startRank frontSlot at left
    omega
  by_contra! bad
  have u := P.place_lt l (show 43+33*k < 31+33*(i+1) by omega)
  exact (not_lt.mpr u.le) right

theorem mobile_ribbon (H : P.Scaled) (jk : j ≤ k) (pay : ∀ i, j ≤ i → i < k →
    P.z 10 i + P.z 10 (i+1) + 2 ≤ P.movement 10 (i+1) false + P.movement 10 (i+1) true) :
    P.Draws 10 (P.startRank 10 j) (P.endRank 10 k) := by
  apply P.straight_ribbon H mobileBlock _ (P.groups_clear 10 pay)
  have t := P.place_lt 10 (show 29+33*j < 43+33*k by omega)
  exact P.spaced_slots 10 _ _ t

def marksStart (l j : ℕ) := P.place l (10+33*j)+1
def marksEnd (l j : ℕ) := P.place l (29+33*j)

theorem marks_order (l j : ℕ) : P.marksStart l j < P.marksEnd l j :=
  P.spaced_slots l _ _ (P.place_lt l (show 10+33*j < 29+33*j by omega))

theorem marks_outside (l j : ℕ) {x t : ℕ} {b : Bool}
    (lo : P.marksStart l j ≤ x) (hi : x < P.marksEnd l j)
    (act : P.size.kind l x = .active t b) : False := by
  have m := P.slot_range l act
  rcases lt_or_ge t j with lt|ge
  · have u : P.frontSlot l t < P.place l (10+33*j) :=
      P.place_lt l (show 33+33*t < 10+33*j by omega)
    unfold marksStart at lo
    omega
  have u : P.marksEnd l j < P.backSlot l t :=
    P.place_lt l (show 29+33*j < 31+33*t by omega)
  omega

theorem marks_ribbon (H : P.Scaled) (h : Program.Block l) (j : ℕ) :
    P.Draws l (P.marksStart l j) (P.marksEnd l j) := by
  apply P.straight_ribbon H h (P.marks_order _ _)
  intro i _ lo hi
  rcases lt_or_ge i j with lt|ge
  · have u : P.frontSlot l i < P.place l (10+33*j) :=
      P.place_lt l (show 33+33*i < 10+33*j by omega)
    unfold marksStart at lo
    omega
  have u : P.marksEnd l j < P.backSlot l (i+1) :=
    P.place_lt l (show 29+33*j < 31+33*(i+1) by omega)
  omega

end SquareHP.Rails.Size.Plan
