module

public import SquareHP.VisitDrives

/-! A visit in physical coordinates. The column has sides a and b.
    The westward object has ports E and W at height h. Descend at
    X, rise at V and use the overhead band around Y. -/
@[expose] public section
namespace SquareHP.Draw

structure Visit where
  a : ℤ
  b : ℤ
  V : ℤ
  X : ℤ
  W : ℤ
  E : ℤ
  h : ℤ
  floor : ℤ
  Y : ℤ
  Z : ℤ
  d : ℤ
  M : ℤ

namespace Visit
variable (g : Visit)

def Valid :=
  10 < g.Z ∧ 4 < g.d ∧ 0 < g.M ∧ g.M < g.Z ∧
  g.a < g.V-g.d ∧ g.V+g.d < g.W ∧ g.W < g.E ∧ g.E < g.X-g.d ∧ g.X+g.d < g.b ∧
  g.h+4 < 93*g.Z ∧ 99*g.Z+4 < g.Y

def interior (p : Site) :=
  g.a ≤ p.1 ∧ p.1 ≤ g.b ∧ g.h-2 ≤ p.2 ∧ p.2 ≤ g.Y+2 ∧
  (g.Y-2 ≤ p.2 ∨ (g.V-g.d ≤ p.1 ∧ p.1 ≤ g.X+g.d))

def body (p : Site) := g.V+g.d < p.1 ∧ p.1 < g.X-g.d ∧ g.floor ≤ p.2 ∧ p.2+4 < g.Y

def upper := 96*g.Z
def lower := g.upper-g.M

def markBox (p : Site) :=
  g.X-g.d ≤ p.1 ∧ p.1 ≤ g.X+g.d ∧ g.lower ≤ p.2 ∧ p.2 ≤ g.upper

def inbound (S : Regions) := arrival g.b g.X g.Y (99*g.Z) (98*g.Z) g.upper S
def approach (T : Regions) := entry g.X g.E g.lower (94*g.Z) (93*g.Z) g.h T
def outbound := westRise g.W g.V g.a g.h g.Y

def inCost := arrivalCost g.b g.X g.Y (99*g.Z) (98*g.Z) g.upper
def approachCost := entryCost g.X g.E g.lower (94*g.Z) (93*g.Z) g.h
def outCost := (g.W-g.a+g.Y-g.h).toNat

def firstFan (n : Costs) (S : Regions) := Fall g.X (99*g.Z) (98*g.Z) g.d n S
def secondFan (n : Costs) (S : Regions) := Fall g.X (94*g.Z) (93*g.Z) g.d n S

variable {g} {S T : Regions} {n : Costs}

theorem Valid.inbound (v : g.Valid) (f : g.firstFan n S) :
    Bundle (westPort g.b g.Y) (southPort g.X g.upper)
      (fun r => g.inCost r+n r) (g.inbound S) := by
  apply Fall.arrival_bundle f
  all_goals unfold Valid at v; try simp only [upper]
  all_goals omega

theorem Valid.approach (v : g.Valid) (f : g.secondFan n T) :
    Bundle (southPort g.X g.lower) (westPort g.E g.h)
      (fun r => g.approachCost r+n r) (g.approach T) := by
  apply Fall.entry_bundle f
  all_goals unfold Valid at v; try simp only [lower,upper]
  all_goals omega

theorem Valid.outbound (v : g.Valid) :
    Bundle (westPort g.W g.h) (westPort g.a g.Y) (fun _ => g.outCost) g.outbound := by
  unfold Valid at v
  exact west_rise (by omega) (by omega) (by omega)

end Visit
end SquareHP.Draw
