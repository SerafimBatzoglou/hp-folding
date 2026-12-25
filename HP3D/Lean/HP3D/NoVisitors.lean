module

public import HP3D.ClearLane

/-! Exclude both possible visitors. Even an owner of a matched gap cannot move onto a reserved transverse position. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

open Mode
def still (z : Scene) := ¬D z ∧ (M (low z) ∨ Exchange.Single z)
def quiet (z : Scene) := still z ∧ (M (low z) ∨ ¬D (next z))

theorem no_owner : ∀ᶠ z in bulk,
    M (low z) ∨ Exchange.Single z → ∀ i, At z i → ¬Release.owner z.fits z.i.1 i := by
  filter_upwards [interior,target_read] with z g r h i a v
  have hk := (index_ok g).1
  rcases h with h|h
  · rw [low,M,r] at h
    have y := v.2.2.2.2.2
    rw [a.2,h] at y
    contradiction
  rw [Exchange.Single,sees,z.s.lookup_eq z.fits hk (inner_ok g).1 a.1 a.2,
    Exchange.unitGap,decide_eq_true_eq] at h
  obtain ⟨l,b,_⟩ := Line.spare_info v.2.1
  have x := (at_gap z.fits Release.quiet hk a.1).trans h
  rw [Scan.gap,List.getElem?_eq_getElem l,Option.getD_some] at x
  omega

theorem no_current : ∀ᶠ z in bulk, still z → ∀ i, At z i → (lineAt z).mode i = stay := by
  filter_upwards [mode_at,no_owner] with z d e h i a
  rw [d i a,ite_eq_right (e h.2 i a),ite_eq_right h.1]

theorem no_previous : ∀ᶠ z in bulk, M (p (low z)) ∨ ¬D z →
    ∀ i, At z i → (lineAt z).mode i ≠ Mode.lifted ∧ (lineAt z).mode i ≠ over := by
  filter_upwards [mode_at,freed] with z d e h i a
  rw [d i a]
  by_cases c : D z
  · have b := fun x => (e.mpr x) (h.resolve_right (not_not.mpr c))
    have f : ¬canLift z.s z.a z.r z.i.1 z.i.2 := fun g => b g.1.2.2.2
    have u : ¬canPass z.s z.a z.r z.i.1 z.i.2 := fun g => b g.1.2.2.2
    simp [c,orderAt,Endcap.policy,Release.order,instructions,f,u]
    split_ifs <;> simp
  simp [c]
  split <;> simp

theorem both : ∀ᶠ z in bulk, quiet z → ∀ i, At z i → ∀ t,
    ¬(lineAt z).abroad i 0 t ∧ ¬(lineAt z).abroad (i+1) (-1) t := by
  filter_upwards [no_current,ahead.via no_previous,right_step,ahead_eq,forward,
      below.via previous_next] with z d e u k l b h i g t
  have v : M (p (low (next z))) ∨ ¬D (next z) := by
    rw [show low (next z) = next (low z) from l,show p (next (low z)) = low z from b]
    exact h.2
  have w := e v (i+1) (u i g)
  simp only [lineAt,Move.go,k.1] at w
  refine ⟨fun a => a.1 (d h.1 i g),?_⟩
  rintro ⟨_,⟨a,_⟩|⟨_,a|a⟩⟩
  · norm_num at a
  · exact w.1 a
  exact w.2 a.1

end Assembly
end Scene
end
end HP3D.Profile
