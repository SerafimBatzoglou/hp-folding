module

public import HP3D.ReturnDelivery

/-! Choose a direction before observing any shifts. For every subsequent pair of observations realize every permitted quote, including ties. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace LocalPath
open Grid Lower FccHP Face

def stock (k : ℕ) (i j : Side) : Route → Finset Site
  | .contour => ∅
  | .positive => positiveBank (decide (k < 4) && j.2)
  | .negative | .pair | .nested => donors false i.2
  | .front | .deep => donors true j.2
  | .down | .center => donors false false
  | .up => donors true false

def Realizes (w : Gaps) (p q : ℤ) (k : ℕ) (hh : Bool) (i j : Side) (r : Route) :=
  Delivery w (Allowed p q r.backwardReach r.forwardReach) (pt 0 p 0) (pt 1 q 0)
    (stock k i j r) (30+10*k) (Route.quote k hh i j r)

variable {w : Gaps} {p q : ℤ} {k : ℕ} {hh : Bool}

theorem detour (b : Buffered w) (d : p-1 ≤ q ∧ q ≤ p+1) (e : positives w = k+1)
    (i j : Side) (hh : Bool) : Realizes w p q k hh i j .contour := by
  obtain ⟨v,t,s,g,_⟩ := fallback (w:=w) d (by omega) false
  exact external (D:=∅) (u:=0) b v t s g (B:=∅) (by simp [Seen]) (Nat.zero_le _) (by omega)

def Ready (w : Gaps) (p q : ℤ) (k : ℕ) (plus hh : Bool) :=
  ∀ i j : Side, ∀ r, Route.allowed k plus i j r → Realizes w p q k hh i j r

theorem ready (b : Buffered w) (a : 0 ≤ p ∧ p ≤ 2) (c : 0 ≤ q ∧ q ≤ 2)
    (d : p-1 ≤ q ∧ q ≤ p+1) (e : positives w = k+1) (correct : hh = true ↔ Double w) :
    ∃ plus, Ready w p q k plus hh := by
  by_cases z : k = 0
  · refine ⟨true,fun i j r h => ?_⟩
    cases r
    · exact detour b d e i j _
    all_goals simp [Route.allowed,z] at h
  obtain ⟨plus,l⟩ := direction e (by omega) a c d hh correct
  refine ⟨plus,fun i j r h => ?_⟩
  cases r with
  | contour => exact detour b d e i j _
  | positive =>
    rw [h.2.1] at l
    have g := short_path b (l i (j.1,decide (k<4) && j.2)) k
    by_cases t : k < 4 <;>
      simpa [Realizes,Route.quote,Route.forwardReach,Route.backwardReach,stock,pool,corridor,t]
        using g
  | negative =>
    rw [h.2.1] at l
    exact short_path b (l i j) k
  | pair => exact pair_path b a c e.ge h.1 false i.2
  | front => exact pair_path b a c e.ge h.1 true j.2
  | nested => exact long_path b a c e.ge h.1 (.double false) i.2
  | deep => exact long_path b a c e.ge h.1 (.double true) j.2
  | down => exact long_path b a c e.ge (le_trans (by decide : 7 ≤ 13) h.1) .down false
  | center => exact long_path b a c e.ge (le_trans (by decide : 7 ≤ 13) h.1) .center false
  | up => exact long_path b a c e.ge (le_trans (by decide : 7 ≤ 13) h.1) .up false

end LocalPath

end HP3D.Profile.Runs.Returns
