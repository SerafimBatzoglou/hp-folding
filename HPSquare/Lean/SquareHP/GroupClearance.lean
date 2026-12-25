module

public import SquareHP.PlanHeights

/-! The two movement spacers between successive groups pay for
    both possible overhangs. A strict gap propagates across any
    number of intervening groups. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) (l : ℕ) {a b j k : ℕ}

def backSlot (j : ℕ) := P.place l (31+33*j)
def frontSlot (j : ℕ) := P.place l (33+33*j)
def west (j : ℕ) := (P.axisX l (P.backSlot l j):ℤ)-P.z l j
def east (j : ℕ) := (P.axisX l (P.frontSlot l j):ℤ)+P.z l j+1

def Clear (a b : ℕ) : Prop :=
  ∀ j, j+1 < P.size.countF l → a ≤ P.frontSlot l j → P.backSlot l (j+1) < b →
    P.z l j + P.z l (j+1) + 2 ≤ P.movement l (j+1) false + P.movement l (j+1) true

theorem group_order (j : ℕ) : P.backSlot l j < P.frontSlot l j :=
  P.place_lt l (show 31+33*j < 33+33*j by omega)

theorem before_group (lt : j < k) : P.frontSlot l j < P.backSlot l k :=
  P.place_lt l (show 33+33*j < 31+33*k by omega)

theorem slot_range {x : ℕ} {last : Bool} (h : P.size.kind l x = .active j last) :
    P.backSlot l j ≤ x ∧ x ≤ P.frontSlot l j := by
  have e := (P.from_kind l h).2
  have u := P.group_order l j
  cases last
  · change x = P.backSlot l j at e
    omega
  change x = P.frontSlot l j at e
  omega

theorem longitudinal (j : ℕ) (valid : j+1 ≤ P.size.countF l) :
    P.axisX l (P.frontSlot l j) + P.movement l (j+1) false + P.movement l (j+1) true ≤
      P.axisX l (P.backSlot l (j+1)) := by
  let x := P.place l (10+33*(j+1))
  let y := P.place l (29+33*(j+1))
  have m : Monotone (P.axisX l) := (P.timer_mono l 2).monotone
  have u := m (show P.frontSlot l j ≤ x from
    (P.place_lt l (show 33+33*j < 10+33*(j+1) by omega)).le)
  have v := m (show x+1 ≤ y from
    P.place_lt l (show 10+33*(j+1) < 29+33*(j+1) by omega))
  have w := m (show y+1 ≤ P.backSlot l (j+1) from
    P.place_lt l (show 29+33*(j+1) < 31+33*(j+1) by omega))
  have e : P.listStep l 2 x = P.movement l (j+1) false := (P.list_move l 2 valid).1
  have f : P.listStep l 2 y = P.movement l (j+1) true := (P.list_move l 2 valid).2
  have xstep : P.axisX l (x+1) = P.axisX l x + P.movement l (j+1) false :=
    (P.timer_next l 2 x).trans (congrArg _ e)
  have ystep : P.axisX l (y+1) = P.axisX l y + P.movement l (j+1) true :=
    (P.timer_next l 2 y).trans (congrArg _ f)
  omega

theorem clear_next (cl : P.Clear l a b) (v : j+1 < P.size.countF l)
    (lo : a ≤ P.frontSlot l j) (hi : P.backSlot l (j+1) < b) :
    P.east l j < P.west l (j+1) := by
  have := cl j v lo hi
  have := P.longitudinal l j v.le
  unfold east west
  omega

theorem clear_later (cl : P.Clear l a b) (lt : j < k) (v : k < P.size.countF l)
    (lo : a ≤ P.frontSlot l j) (hi : P.backSlot l k < b) :
    P.east l j < P.west l k := by
  induction k, lt using Nat.le_induction with
  | base => exact P.clear_next l cl v lo hi
  | succ k lt ih =>
    have p := P.before_group l (show j < k from lt)
    have q := P.group_order l k
    have t := P.before_group l (show k < k+1 by omega)
    have u := ih (by omega) (by omega)
    have w := P.clear_next l cl v (by omega) hi
    have e : P.west l k ≤ P.east l k := by
      have m : P.axisX l (P.backSlot l k) < P.axisX l (P.frontSlot l k) :=
        P.timer_mono l 2 q
      unfold west east
      omega
    exact u.trans (e.trans_lt w)

end SquareHP.Rails.Size.Plan
