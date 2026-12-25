module

public import HP3D.Absences

/-! Local conditions paying for transfers and shifted bypasses. The latter reserve two more ordered units for side changes. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Extension
open Terminal

def clearBill (z : Scene) := ¬payable z ∧ ¬tail z ∧ ¬EvenRun.maximal z
def forwardClear (z : Scene) := ¬erased (below.go z) ∧ ¬erased (slant.go z)
def relayable (z : Scene) := clearBill z ∧ forwardClear z ∧ S z ∧ (erased z ∨ remainder z = 5)
def shiftable (z : Scene) := clearBill z ∧ forwardClear z ∧ ¬F z ∧ erased z

theorem clear_claims : ∀ᶠ z in bulk, clearBill z →
    claims z = 4*flag Exchange.event z ∧ ¬restored z := by
  filter_upwards [Terminal.bill,returned] with z b e u
  obtain ⟨p,t,m⟩ := u
  exact ⟨by simp [claims,billTotal,b,flag,p,t,m],fun h => p (e.mp h).2⟩

variable (p q : Event)
theorem credit (z : Scene) : 0 ≤ edges q z := mul_nonneg (by norm_num) (flag_ge ..)

theorem relay_cost : ∀ᶠ z in bulk, relayable z → (p z ↔ erased z) →
    cost (combined p) z + 5 ≤ budget (combined p) (edges q) z := by
  filter_upwards [clear_claims,Exchange.flags,Revision.cost_at (combined p),Bond.transfer_bound]
    with z h v b l u e
  obtain ⟨a,⟨c,d⟩,s,m⟩ := u
  obtain ⟨x,y⟩ := h a
  rw [flag_off (show ¬ Exchange.event z from fun t => (v t).2.1 s),mul_zero] at x
  unfold cost budget
  rw [x]
  by_cases t : erased z
  · have r : combined p z := .inr (e.mpr t)
    rw [b t r,ite_eq_left s,Bond.gate,ite_eq_left r]
    linarith only [l c d,remainder_ge z,credit q z]
  have r : ¬combined p z := fun j => t (e.mp (j.resolve_left y))
  have g : Revision.savedCost (combined p) z = 0 :=
    ite_eq_right (show ¬Revision.mask (combined p) z z.i from r)
  rw [m.resolve_left t,g,Bond.gate,ite_eq_right r]
  linarith only [credit q z]

theorem shift_cost : ∀ᶠ z in bulk, shiftable z → p z →
    cost (combined p) z + 2*(3 + Bond.absent z) + 2 ≤ budget (combined p) (edges q) z := by
  filter_upwards [clear_claims,Exchange.flags,Revision.cost_at (combined p),Bond.shift_bound]
    with z h v b l u e
  obtain ⟨a,⟨c,d⟩,f,t⟩ := u
  have r : combined p z := .inr e
  unfold cost budget
  rw [(h a).1,Bond.gate,ite_eq_left r,b t r]
  by_cases s : S z
  · rw [ite_eq_left s,flag_off (show ¬ Exchange.event z from fun g => (v g).2.1 s)]
    linarith only [l f c d,remainder_ge z,credit q z]
  rw [ite_eq_right s]
  linarith only [l f c d,remainder_ge z,credit q z,flag_le Exchange.event z]

end Extension
end Scene
end
end HP3D.Profile
