module

public import HP3D.SideRules

/-! Test disjointness, feasibility, safety of moved credits, and local prices for all row summaries. No near or far test is used to exclude overlapping claims. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier
open Run Terminal

namespace Table

def allows (a b : Bool) := !a || b

def access (t : Target) (g : Guard) :=
  (t.initial && !g.here && !g.before) || (t.kind == .left && !g.before) ||
    (t.kind == .right && !g.after)

def exchange (s : Source) (t : Target) (g : Guard) :=
  t.single && (!t.prior || !g.before) && ((s == .laterD && !t.follows) || s.matched)

def protects (s : Source) (t : Target) (g : Guard) :=
  allows (s == .firstW) ((allows (t.kind == .firstOne) (!g.here || g.fresh)) &&
    (allows (t.single && t.prior) (!g.before)))

def allowed (s : Source) (t : Target) (g : Guard) (r : Rule) : Bool :=
  s != .off && t.active &&
  allows r.fixed (fixedStart s t) &&
  !(s.first && t.fresh) &&
  allows (access t g) (!s.first && s.double && t.follows) &&
  !(s.short && t.kind == .firstLong && g.safe) &&
  !(s.short && t.kind == .lateOne && !g.here) &&
  protects s t g &&
  decide (r.points ≤ 6) &&
  allows (s.short || exchange s t g) (decide (r.points ≤ 2)) &&
  allows (s.double && (t.follows || !fixedStart s t)) (decide (r.points ≤ 3))

def bools := [false,true]
def sources : List Source := [.laterD,.firstD,.laterA,.firstA,.laterW,.firstW,.off]
def kinds : List Kind := [.openSlot,.left,.right,.neither,.single,.matched,
  .firstOne,.firstLong,.lateOne,.lateLong]
def prevs : List Previous := [.free,.busy,.miss]
def targets := kinds.flatMap (fun k => prevs.flatMap (fun p => bools.map (Target.mk k p)))
def guards := bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c =>
  bools.flatMap fun d => bools.map (Guard.mk a b c d)

def candidates (s : Source) (t : Target) :=
  rules.filter fun r => r.source == s && r.target t

def validList (s : Source) (t : Target) (g : Guard) : List Rule → Bool
  | [] => true
  | [r] => allowed s t g r
  | _ => false

def inspect (s : Source) (t : Target) (rs : List Rule) := guards.all fun g =>
  validList s t g (rs.filter fun r => r.gate.passes g)

def exhaustive := sources.all fun s => targets.all fun t => inspect s t (candidates s t)

set_option maxHeartbeats 6000000 in
theorem checked : exhaustive = true := by decide +kernel

end Table

end Side
end Scene
end
end HP3D.Profile
