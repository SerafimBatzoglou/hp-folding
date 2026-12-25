module
public import TriAPX.GuardBoxes

/-! A route with two absolute times. A reading on either subinterval
has the same absolute time on a joined leg. -/
@[expose] public section
namespace TriAPX.Patch

structure Leg (a b : ℤ) (p q : Site) (U : Site → Prop) where
  path : Route
  start : path.start = p
  finish : path.finish = q
  clock : a+path.len = b
  sites : ∀ {z}, path.visits z → U z

namespace Leg
variable {a b c : ℤ} {p q r : Site} {U V : Site → Prop}
  (A : Leg a b p q U) (B : Leg b c q r V)
  (h : ∀ z, U z → V z → z = q)

def reads (t : ℤ) (z : Site) := A.path.Shows (t-a) z

theorem meet (g : ∀ z, U z → V z → z = q) : A.path.Meets B.path where
  edge := A.finish.trans B.start.symm
  overlap z x y := (g z (A.sites x) (B.sites y)).trans A.finish.symm

def join (g : ∀ z, U z → V z → z = q) : Leg a c p r (fun z => U z ∨ V z) where
  path := A.path.append B.path (A.meet B g)
  start := (Route.append_start ..).trans A.start
  finish := (Route.append_finish ..).trans B.finish
  clock := by
    change a+(A.path.len+B.path.len) = c
    rw [←add_assoc,A.clock,B.clock]
  sites m := ((Route.append_visits ..).mp m).imp A.sites B.sites

theorem left {t : ℤ} {z : Site} (m : A.reads t z) : (A.join B h).reads t z :=
  Route.Shows.keep m (A.meet B h)

theorem right {t : ℤ} {z : Site} (m : B.reads t z) : (A.join B h).reads t z := by
  have g := Route.Shows.add m (A.meet B h)
  rw [show A.path.len+(t-b) = t-a by have := A.clock; omega] at g
  exact g

theorem zero (L : Leg 0 b p q U) {t : ℤ} {z : Site} (m : L.reads t z) :
    L.path.Shows t z := by
  simpa only [reads,sub_zero] using m

end Leg
end TriAPX.Patch
