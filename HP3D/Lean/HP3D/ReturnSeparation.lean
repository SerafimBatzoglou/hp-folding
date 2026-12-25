module

public import HP3D.ReturnGuard

/-! For a fixed face, distinct source pairs have disjoint reserved footprints. No geometric path choice on another row has to be known in advance. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


structure Reservation where
  x : ℤ
  z : ℤ
  k : ℕ
  plus : Bool
  i : Side
  j : Side
  route : Route
  ok : Route.allowed k plus i j route

namespace Reservation

def covers (p : Reservation) (x : ℤ) := x = p.x ∨ x = p.x+1

def zone (p : Reservation) (x z : ℤ) :=
  p.covers x ∧ p.z-p.route.backwardReach ≤ z ∧ z ≤ p.z+p.route.forwardReach

def Guarded (p : Reservation) (free : ℤ → ℤ → Prop) :=
  ∀ x, p.covers x → ¬ free x p.z ∧
    ∀ z, p.z-p.i.1 ≤ z → z ≤ p.z+p.j.1 → z ≠ p.z → free x z

variable {free : ℤ → ℤ → Prop} {p q : Reservation} {x z : ℤ}

theorem Guarded.spill (a : p.Guarded free) (u : p.zone x z) (h : z ≠ p.z) : free x z := by
  have := Route.clearance p.ok
  exact (a x u.1).2 z (by have := u.2; omega) (by have := u.2; omega) h

theorem Guarded.ordered (a : p.Guarded free) (b : q.Guarded free)
    (u : p.covers x) (v : q.covers x) (h : p.z < q.z) :
    p.z + p.route.forwardReach < q.z - q.route.backwardReach := by
  have l : p.z + p.j.1 < q.z := by
    by_contra! e
    exact (b x v).1 ((a x u).2 q.z (by omega) e h.ne')
  have r : p.z < q.z - q.i.1 := by
    by_contra! e
    exact (a x u).1 ((b x v).2 p.z e (by omega) h.ne)
  have s := Route.clearance p.ok
  have t := Route.clearance q.ok
  omega

theorem Guarded.separate (a : p.Guarded free) (b : q.Guarded free)
    (same : p.z = q.z → ∀ w, p.covers w → ¬q.covers w)
    (u : p.zone x z) (v : q.zone x z) : False := by
  rcases lt_trichotomy p.z q.z with h|h|h
  · exact (not_lt_of_ge (v.2.1.trans u.2.2)) (a.ordered b u.1 v.1 h)
  · exact same h x u.1 v.1
  exact (not_lt_of_ge (u.2.1.trans v.2.2)) (b.ordered a v.1 u.1 h)

def region (p : Reservation) : Set Grid.Cell := {c | p.zone (c 0) (c 2)}

theorem disjoint {α : Type} (R : α → Reservation) (s : Set α)
    (a : ∀ i ∈ s, (R i).Guarded free)
    (same : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i).z = (R j).z →
      ∀ w, (R i).covers w → ¬(R j).covers w) :
    s.PairwiseDisjoint (fun i => (R i).region) := by
  intro i hi j hj ne
  exact Set.disjoint_left.mpr fun _ u v => (a i hi).separate (a j hj) (same i hi j hj ne) u v

end Reservation

end HP3D.Profile.Runs.Returns
