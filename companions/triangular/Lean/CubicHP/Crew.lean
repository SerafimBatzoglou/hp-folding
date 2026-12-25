module

public import CubicHP.Requests

/-! Four leaf roles and a fixed return rail. After a switch the
    outgoing supply rail is the next incoming rail. The active data
    rail becomes the next outgoing supply rail. -/
@[expose] public section
namespace CubicHP.Build

structure Crew where
  ab : Rail
  bc : Rail
  enter : Rail
  leave : Rail

namespace Crew
variable (r : Crew)

def arms := [r.ab,r.bc,r.enter,r.leave]

def next : Side → Crew
  | .AB => ⟨r.enter,r.bc,r.leave,r.ab⟩
  | .BC => ⟨r.ab,r.enter,r.leave,r.bc⟩

def Fits (b : Rail) := ∀ a ∈ r.arms, alongX b a

theorem perm (s : Side) : (r.next s).arms.Perm r.arms := by
  rw [List.perm_iff_count]
  intro x
  cases s <;> simp only [next,arms,List.count_cons,List.count_nil] <;> omega

theorem Fits.move {r : Crew} {b : Rail} (h : r.Fits b) (s : Side) : (r.next s).Fits b :=
  fun a m => h a ((r.perm s).mem_iff.mp m)

def rails (b : Rail) := b :: r.arms

def fleet (b : Rail) (f : Rail → Piece) := bag ((r.rails b).flatMap f)

theorem fleet_eq (b : Rail) (f : Rail → Piece) :
    r.fleet b f = bag (f b) + bag (f r.ab) + bag (f r.bc) + bag (f r.enter) + bag (f r.leave) := by
  simp only [fleet,rails,arms,List.flatMap_cons,List.flatMap_nil,List.append_nil,bag_append,
    add_assoc]

theorem fleet_perm {r u : Crew} (h : u.arms.Perm r.arms) (b : Rail) (f : Rail → Piece) :
    u.fleet b f = r.fleet b f :=
  Multiset.coe_eq_coe.mpr (List.Perm.flatMap_right f (List.Perm.cons b h))

def board (b : Rail) (x : ℤ) (n : List ℕ) := r.fleet b fun a => bar x a (core n)

theorem board_next (s : Side) (b : Rail) (x : ℤ) (n : List ℕ) :
    (r.next s).board b x n = r.board b x n := fleet_perm (r.perm s) _ _

end Crew
end CubicHP.Build
