module

public import CubicHP.Crew

/-! Simultaneous data bridges and the straight supply bridge. -/
@[expose] public section
namespace CubicHP.Build

structure Trio where
  ab : Piece
  bc : Piece
  ac : Piece

def Trio.total (p : Trio) := bag p.ab + bag p.bc + bag p.ac

namespace Crew
variable (r : Crew) (b : Rail) (x : ℤ)

def bridges : Side → Trio
  | .AB => ⟨shuttle x r.ab b r.enter,straight x r.bc 2,straight x r.leave 2⟩
  | .BC => ⟨straight x r.ab 2,shuttle x r.bc b r.enter,straight x r.leave 2⟩

theorem event (fit : r.Fits b) (s : Side) :
    Connect (r.bridges b x s).ab (gap (stroke s .AB)) (x,r.ab) (x+14,(r.next s).ab) ∧
    Connect (r.bridges b x s).bc (gap (stroke s .BC)) (x,r.bc) (x+14,(r.next s).bc) ∧
    Connect (r.bridges b x s).ac (gap 2) (x,r.leave) (x+14,(r.next s).enter) := by
  have plain (a : Rail) : Connect (straight x a 2) (gap 2) (x,a) (x+14,a) := by
    simpa only [show x+4+5*↑(2 : ℕ) = x+14 by omega] using straight_connect x a 2
  have active (a : Rail) (m : a ∈ r.arms) :=
    shuttle_connect x (a := a) (b := b) (c := r.enter) (adj_symm (fit a m))
      (fit _ (by simp [arms]))
  cases s with
  | AB => exact ⟨active _ (by simp [arms]),plain _,plain _⟩
  | BC => exact ⟨plain _,active _ (by simp [arms]),plain _⟩

theorem partition (s : Side) :
    (r.bridges b x s).total + bag (high x r.enter b) + bag (low (x+14) b (r.next s).leave) =
      r.fleet b (fun a => straight x a 2) := by
  cases s with
  | AB =>
    simp only [fleet_eq,bridges,Trio.total,next]
    rw [show bag (straight x b 2) + bag (straight x r.ab 2) +
        bag (straight x r.bc 2) + bag (straight x r.enter 2) =
        (bag (straight x r.ab 2) + bag (straight x b 2) + bag (straight x r.enter 2)) +
          bag (straight x r.bc 2) by ac_rfl,← shuttle_partition]
    ac_rfl
  | BC =>
    simp only [fleet_eq,bridges,Trio.total,next]
    rw [show bag (straight x b 2) + bag (straight x r.ab 2) +
        bag (straight x r.bc 2) + bag (straight x r.enter 2) =
        (bag (straight x r.bc 2) + bag (straight x b 2) + bag (straight x r.enter 2)) +
          bag (straight x r.ab 2) by ac_rfl,← shuttle_partition]
    ac_rfl

end Crew
end CubicHP.Build
