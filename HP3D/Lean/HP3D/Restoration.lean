module

public import HP3D.BondEnds

/-! Charge at both restored endpoints if necessary. A single incident sum suffices regardless of simultaneity. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Way
namespace Bond

def gate (p : Event) (f : Field) (z : Scene) := if p z then f z else 0
def survive (p : Event) (k : Bond) := gate (fun z => ¬p z ∧ ¬p (k.step.go z)) k.due

variable (L : Limit) (p : Event) {f g : Field} (k : Bond)

theorem fixed_gate (h : Fixed f) : Fixed (gate p f) := by
  obtain ⟨c,l,t⟩ := h
  refine ⟨c,l,fun z => ?_⟩
  unfold gate; split; exact t _; rwa [abs_zero]

theorem fixed_survive : Fixed (survive p k) := fixed_gate _ k.fixed

theorem plus (h : Fixed f) (t : Fixed g) :
    mean L (gate p (fun z => f z + g z)) = mean L (gate p f) + mean L (gate p g) := by
  rw [← add L (fixed_gate p h) (fixed_gate p t)]
  apply congrArg (mean L)
  funext z; unfold gate; split <;> simp

theorem loss : mean L k.due ≤ mean L (survive p k) + mean L (gate p k.due) +
    mean L (gate p k.incoming) := by
  have a := fixed_survive p k
  have b := fixed_gate p k.fixed
  have c := fixed_gate p k.incoming_fixed
  have n (z : Scene) : 0 ≤ gate p k.incoming z := by
    unfold gate; split
    · exact k.nonnegative _
    exact le_rfl
  have d := compare L k.fixed ((a.add b).add (k.step.fixed c)) (by
    filter_upwards [k.step.undo] with z e
    simp only [survive,gate,incoming,e]
    have q := k.nonnegative z
    by_cases h : p z <;> by_cases v : p (k.step.go z) <;> simp [h,v,q])
  rw [add L (a.add b) (k.step.fixed c),add L a b,k.step.preserve L c n] at d
  exact d

theorem cross_loss (w : Way) : mean L (opposite w).due ≤
    mean L (survive p (opposite w)) + 2*mean L (gate p (opposite w).due) := by
  have e := loss L p (opposite w)
  have t := congr L (fixed_gate p (opposite w).incoming_fixed)
    (fixed_gate p (opposite w).fixed) (by
      filter_upwards [cross_swap w] with z h
      change gate p (fun y => due (opposite w) ((other w).go y)) z = _
      simp only [gate,h])
  rw [t] at e
  linarith only [e]

theorem gate_load : mean L (gate p load) =
    mean L (gate p direct.due) + mean L (gate p oblique.due) +
    mean L (gate p direct.incoming) + mean L (gate p oblique.incoming) +
    mean L (gate p (opposite flat).due) + mean L (gate p (opposite tilt).due) +
    mean L (gate p (opposite high).due) := by
  have a := direct.fixed.add oblique.fixed
  have b := a.add direct.incoming_fixed
  have c := b.add oblique.incoming_fixed
  have d := c.add (opposite flat).fixed
  have e := d.add (opposite tilt).fixed
  unfold load
  rw [plus L p e (opposite high).fixed,plus L p d (opposite tilt).fixed,
    plus L p c (opposite flat).fixed,plus L p b oblique.incoming_fixed,
    plus L p a direct.incoming_fixed,plus L p direct.fixed oblique.fixed]

theorem restore_loss : total L due ≤ total L (survive p) + 2*mean L (gate p load) := by
  unfold total
  rw [gate_load]
  linarith only [loss L p direct,loss L p oblique,cross_loss L p flat,cross_loss L p tilt,
    cross_loss L p high]

end Bond
end Scene
end
end HP3D.Profile
