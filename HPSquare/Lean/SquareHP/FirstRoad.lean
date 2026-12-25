module

public import SquareHP.PassBounds
public import SquareHP.FirstTurn

/-! From the last H of the frame train to the first visit column.
    Retain lane information on the low run and at the eastern edge
    of the first visit to control the two joins. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment)

def initialSweep := P.sweepLength (A.s.visitAt A.s.m) (P.colR A.s.m) A.gateR
def firstCost (r : ℕ) :=
  (A.gateR-A.trainE).toNat+
  rightCost A.gateR A.turnR A.s.frameY (A.homeY A.s.m) r + P.initialSweep

def firstRoad (p : Site) := P.PassRegion (A.s.visitAt A.s.m) p ∧
  P.colR A.s.m ≤ p.1 ∧ p.1 ≤ A.gateR

def climbSide (A : Instance) (p : Site) :=
  A.gateR < p.1 ∧ p.1 ≤ A.turnR+2 ∧ A.s.frameY-2 ≤ p.2 ∧ p.2 ≤ A.homeY A.s.m+2

def fromTrain : Regions := fun r p =>
  eastLine A.trainE A.gateR A.s.frameY r p ∨ climbSide A p ∨
  (P.firstRoad p ∧ (p.1 = P.colR A.s.m → p = westPort (P.colR A.s.m) (A.homeY A.s.m) r))

structure FirstRoute (U : Regions) : Prop where
  trace : Bundle (eastPort A.trainE A.s.frameY) (westPort (P.colR A.s.m) (A.homeY A.s.m))
    P.firstCost U
  room : ∀ r, r ≤ 4 → ∀ p, U r p → P.fromTrain r p

theorem first_route : ∃ U, P.FirstRoute U := by
  have m := A.first_object
  obtain ⟨S,d,g⟩ := (P.visit_sweeps m).1.route.backward
  have a := A.train_extent.2.1
  have w := A.turn_gap.2
  have h := A.step_up
  have k := A.visit_bound m
  have t := turn_from_train a w h
  have meet : Touch (firstTurn A.trainE A.gateR A.turnR A.s.frameY (A.homeY A.s.m))
      S (westPort A.gateR (A.homeY A.s.m)) := by
    apply d.first_touch
    intro r i s j p b c
    obtain ⟨q,_,z,_,_⟩ := g s j p c
    rcases first_turn_room a w h i b with u|u|u
    · have l := P.pass_bounds k q
      have y := A.levels_room
      unfold eastLine horiz at u
      omega
    · exact (u.1.not_ge z).elim
    exact u
  refine ⟨_,t.join d meet,?_⟩
  intro r i p u
  rcases u with u|u
  · rcases first_turn_room a w h i u with e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    subst p
    have l := (P.first_gap m).2
    exact .inr (.inr ⟨⟨P.gate_west k (.inr rfl) i,l.le,le_rfl⟩,fun eq => (l.ne eq.symm).elim⟩)
  obtain ⟨q,l,z,e,_⟩ := g r i p u
  exact .inr (.inr ⟨⟨q,l,z⟩,e⟩)

end SquareHP.Rails.Instance.Assignment
