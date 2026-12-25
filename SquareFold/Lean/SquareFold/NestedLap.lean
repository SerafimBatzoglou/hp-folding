module

public import SquareFold.NestedRoute

/-! Use all rotations without changing the grant on any of the
subintervals. Both prefix counts have the same additive offset. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)

def NoRoutes (X Y : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (n top : ℕ) :=
  ∀ h, h < n → ∀ d, ¬ Route X Y G d true h (h+n) (top+1)

def shiftGrant (G : ℕ → ℕ → ℕ) (h i j : ℕ) := G (h+i) (h+j)

variable {X Y x y : ℕ → ℕ} {G : ℕ → ℕ → ℕ} {i j k h c n : ℕ}
    {d outer : Bool}

theorem Route.pull
    (cx : ∀ i, h ≤ i → i ≤ h+n → x (i-h) + c = X i)
    (cy : ∀ i, h ≤ i → i ≤ h+n → y (i-h) + c = Y i)
    (r : Route X Y G d outer i j k) (lo : h ≤ i) (hi : j ≤ h+n) :
    Route x y (shiftGrant G h) d outer (i-h) (j-h) k := by
  have step (i j : ℕ) (L R : Bool) (k : ℕ) (a : h ≤ i) (b : i < j) (e : j ≤ h+n)
      (s : Space X Y G i j L R k) :
      Space x y (shiftGrant G h) (i-h) (j-h) L R k := by
    have := cx i a (by omega)
    have := cy i a (by omega)
    have := cx j (by omega) e
    have := cy j (by omega) e
    unfold Space shiftGrant at *
    rw [Nat.add_sub_of_le a,Nat.add_sub_of_le (a.trans b.le)]
    cases L <;> cases R <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  induction r with
  | done => exact .done
  | left il lr rj len ok _ ih =>
    exact .left (by omega) (by omega) (by omega) (by omega)
      (step _ _ _ _ _ lo il (by omega) ok) (ih (by omega) (by omega))
  | right il lr rj len ok _ ih =>
    exact .right (by omega) (by omega) (by omega) (by omega)
      (step _ _ _ _ _ (by omega) rj hi ok) (ih (by omega) (by omega))

namespace Indexed
variable {w : Word} {b : Board w} {U V : Finset ℤ} {u : ℤ} {v : ℕ → ℤ} {top : ℕ}
variable (p : Indexed b U V u n v)
include p

theorem turned_closed (hh : h < n) (hi : i ≤ n) :
    closedAt (turn b U (v h)) (pivot b v n h) n i + loadAt U v h =
      lap n U.card (afterAt U v) (h+i) := by
  rcases hi.lt_or_eq with lt|rfl
  · simpa only [closedAt,ite_eq_left lt] using p.turn_y hh lt
  have e := p.turn_y hh (i := 0) (by omega)
  have card : (turn b U (v h)).card = U.card := p.left.roll_card b.pos (by exact Finset.Subset.rfl) _
  simp only [lap,add_zero,ite_eq_left hh] at e
  simp only [closedAt,lap,card,Nat.add_sub_cancel,ite_eq_right (show ¬ h+i < i by omega),
    ite_eq_right (lt_irrefl i)]
  omega

theorem no_routes (z : Low b top)
    (g : ∀ h, h < n → Grant (turn b U (v h)) (pivot b v n h) n (shiftGrant G h)) :
    NoRoutes (lap n U.card (loadAt U v)) (lap n U.card (afterAt U v)) G n top := by
  intro h hh d bad
  apply (Nat.lt_irrefl (top+1))
  apply Nat.lt_succ_of_le
  apply (p.pivoted hh).route_bound (d := d) z (g h hh)
  have tr := bad.pull (h := h) (n := n)
    (x := loadAt (turn b U (v h)) (pivot b v n h))
    (y := closedAt (turn b U (v h)) (pivot b v n h) n) (c := loadAt U v h)
    (fun i a c => by rw [p.turn_x hh (by omega),Nat.add_sub_of_le a])
    (fun i a c => by rw [p.turned_closed hh (by omega),Nat.add_sub_of_le a]) le_rfl le_rfl
  simpa only [Nat.sub_self,Nat.add_sub_cancel_left] using tr

end Indexed
end SquareFold.Swing.Arcs
