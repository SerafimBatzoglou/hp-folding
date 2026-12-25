module

public import HP3D.ReturnChoice

/-! Tested and occupied row intervals in normalized coordinates. A four-row backward route is always nested. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Probe

variable {ι β : Type} (p : Probe ι β) (x : ι → β)

theorem tail_ok (m i : ℕ) :
    i ≤ p.tail x m i ∧ p.tail x m i ≤ i+m ∧
      ∀ j, i ≤ j → j < p.tail x m i → p.free j (x (p.row j)) = true := by
  induction m generalizing i with
  | zero => simp [tail]; intros; omega
  | succ m ih =>
    have s := ih (i+1)
    rw [tail]
    split
    · rename_i h
      refine ⟨by omega,by omega,?_⟩
      intro j a b
      rcases a.eq_or_lt with rfl|l
      · exact h
      exact s.2.2 _ l b
    exact ⟨le_rfl,by omega,fun _ u h => by omega⟩

theorem observe_ok (m : ℕ) :
    (p.observe m x).1 ≤ m+1 ∧
    (∀ j < (p.observe m x).1, p.free j (x (p.row j)) = true) ∧
    ((p.observe m x).2 = true → p.extra (x (p.row 0)) = true ∧ 0 < (p.observe m x).1) := by
  rw [observe]
  split
  · rename_i h
    obtain ⟨l,u,a⟩ := p.tail_ok x m 1
    refine ⟨by dsimp; omega,?_,fun e => ⟨e,l⟩⟩
    rintro (_|j) e
    · exact h
    exact a _ (by omega) e
  simp

end Probe

namespace Route

def backwardReach : Route → ℤ
  | .negative | .center => 1
  | .pair | .down => 2
  | .nested => 4
  | _ => 0

def forwardReach : Route → ℤ
  | .center => 1
  | .front | .up => 2
  | .deep => 4
  | _ => 0

theorem clearance {r : Route} {k : ℕ} {plus : Bool} {i j : Side}
    (h : allowed k plus i j r) :
    0 ≤ r.backwardReach ∧ r.backwardReach ≤ i.1 ∧
    0 ≤ r.forwardReach ∧ r.forwardReach ≤ j.1 ∧
    (r.forwardReach = 0 ∨ r.forwardReach+2 ≤ j.1) ∧
    r.forwardReach ≤ 4 ∧ (r.backwardReach ≤ 2 ∨ r.backwardReach+4 ≤ i.1) := by
  cases r <;> simp [allowed,backwardReach,forwardReach] at * <;> omega

end Route

end HP3D.Profile.Runs.Returns
