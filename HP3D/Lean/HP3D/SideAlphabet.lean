module

public import HP3D.SideBound

/-! Finite row alphabet for the two side slots and both extensions. All tests here are pure functions on finite data. -/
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

inductive Source
  | laterD | firstD | laterA | firstA | laterW | firstW | off
  deriving DecidableEq

namespace Source
def first (s : Source) := s == firstD || s == firstA || s == firstW
def double (s : Source) := s == firstD || s == laterD
def matched (s : Source) := s == firstA || s == laterA
def short (s : Source) := s == firstW || s == laterW
end Source

inductive Kind
  | openSlot | left | right | neither | single | matched
  | firstOne | firstLong | lateOne | lateLong
  deriving DecidableEq

inductive Previous
  | free | busy | miss
  deriving DecidableEq

structure Target where
  kind : Kind
  prev : Previous
  post : Bool

namespace Target
variable (t : Target)
def active := t.kind != .openSlot
def before := t.prev != .free
def prior := t.prev == .miss
def single := t.kind == .single
def fresh := t.single && !t.before
def initial := t.kind == .firstOne || t.kind == .firstLong
def late := t.kind == .lateOne || t.kind == .lateLong
def follows := t.initial || t.late || t.post
def zero := t.kind == .left || t.kind == .right || t.kind == .neither
end Target

structure Guard where
  before : Bool
  here : Bool
  after : Bool
  safe : Bool
  fresh : Bool

inductive Gate
  | any | center | before | after | emptyBefore | emptyAfter | emptyHere
  | runEnd | block | vacancy | vertical
  deriving DecidableEq

def Gate.passes (u : Gate) (g : Guard) : Bool :=
  match u with
  | .any => true
  | .center => g.here
  | .before => g.before
  | .after => g.after
  | .emptyBefore => !g.before
  | .emptyAfter => !g.after
  | .emptyHere => !g.here
  | .runEnd => g.before && !g.here
  | .block => g.before || g.here
  | .vacancy => (g.before || g.here) && !g.safe
  | .vertical => (g.here && g.fresh) || (g.before && !g.here)

inductive Region
  | main | owner | freeOwner | lateLong | firstLong | firstOne | endAfter | endOther | first
  | alone | busy | afterD | fresh
  deriving DecidableEq

structure Rule where
  source : Source
  region : Region
  fixed : Bool
  gate : Gate
  points : ℕ
  deriving DecidableEq

def fixedStart (s : Source) (t : Target) := s.first || !t.before

def mainGate (s : Source) (t : Target) : Option Gate :=
  if t.zero then
    if s == .laterD && t.follows then some .any
    else if t.kind == .left then some .before else some .after
  else if t.single then
    if s.short then
      if s.first && !t.before then none
      else if s.first && t.prior then some .emptyBefore else some .any
    else if s.double && t.follows && (!s.first || t.before) then some .any
    else if t.prior then some .before else none
  else if s.short && t.initial then none
  else if (s.short && t.late) || (t.initial && (s.first || s.matched)) then some .center
  else some .any

def mainPoints (s : Source) (t : Target) : ℕ :=
  if s.short then 2 else if s.matched || (fixedStart s t && !t.follows) then 6 else 3

def Rule.target (r : Rule) (t : Target) : Bool :=
  t.active &&
  match r.region with
  | .main => r.fixed == fixedStart r.source t && mainGate r.source t == some r.gate &&
      r.points == mainPoints r.source t
  | .owner => t.kind == .neither && t.follows && t.before
  | .freeOwner => t.kind == .neither && t.follows && !t.before
  | .lateLong => t.kind == .lateLong
  | .firstLong => t.kind == .firstLong
  | .firstOne => t.kind == .firstOne
  | .endAfter => t.single && !t.follows && t.prior
  | .endOther => t.single && !t.follows && t.prev == .busy
  | .first => t.initial
  | .alone => t.fresh && !t.follows
  | .busy => t.single && t.prev == .busy
  | .afterD => t.single && t.prior
  | .fresh => t.fresh

end Table

end Side
end Scene
end
end HP3D.Profile
