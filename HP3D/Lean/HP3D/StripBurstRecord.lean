module

public import HP3D.StripBurstTicket
public import HP3D.StripBurstGraph

/-! Both edges of a sparse four-flag record, with a strict rank check and history agreement. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst

structure Record where
  x : Bool
  y : Bool
  z : Bool
  a : Bool
  history : Flags
  height : ℕ
  need : List Ticket

namespace Record

def menu (r : Record) (t : Bool → List Shape) := interpret t r.history (owes r.need)

def edge (t : Bool → List Shape) (r : Record) (b : Bool) (s : Record) : Bool :=
  decide (s.x=r.y ∧ s.y=r.z ∧ s.z=r.a ∧ s.a=b ∧ s.height < r.height ∧
    recent (r.history++[r.x]) s.history.length=s.history) &&
  test t r.history r.x (bill10 r.x r.y r.z) r.need s.need

def check (t : Bool → List Shape) (r s u : Record) :=
  edge t r false s && edge t r true u

variable {t : Bool → List Shape} {r s u : Record} {b : Bool}

def Leads (t : Bool → List Shape) (r : Record) (b : Bool) (s : Record) :=
  s.x=r.y ∧ s.y=r.z ∧ s.z=r.a ∧ s.a=b ∧ s.height<r.height ∧
    Supplies r.x r.y r.z (r.menu t) (s.menu t)

theorem good (p : Book t) (h : edge t r b s) : Leads t r b s := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨x,y,z,a,m,d⟩,e⟩ := h
  refine ⟨x,y,z,a,m,test_ok p ?_ e⟩
  let l := r.history++[r.x]
  refine ⟨l.take (l.length-s.history.length),?_⟩
  exact (List.take_append_drop _ l).symm.trans
    (congrArg (l.take (l.length-s.history.length) ++ ·) d)

theorem both (p : Book t) (h : check t r s u) : Leads t r false s ∧ Leads t r true u :=
  ⟨good p (Bool.and_eq_true_iff.mp h).1,good p (Bool.and_eq_true_iff.mp h).2⟩

end Record

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
