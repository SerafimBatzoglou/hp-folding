module

public import HP3D.RowsApart

/-! Each certified empty row removes a possible debit at a noninitial restoration. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Way
namespace Bond

def vacantUp (z : Scene) := ¬D (below.inverse.go z) ∧ ¬D (slant.inverse.go z)
def vacantSide (z : Scene) := ¬D ((other flat).go z) ∧ ¬D ((other tilt).go z)
def vacantHigh (z : Scene) := ¬D ((other high).go z)
def absent (z : Scene) := flag vacantUp z + flag vacantSide z + flag vacantHigh z

theorem up_discount : ∀ᶠ z in bulk, ¬F z → fromAbove z + flag vacantUp z ≤ 1 := by
  filter_upwards [up_bound,direct.incoming_ends,oblique.incoming_ends,
    below.inverse.via erased_miss,slant.inverse.via erased_miss] with z u a b p q f
  by_cases h : vacantUp z
  · have v : direct.incoming z ≤ 0 := le_of_not_gt fun d => h.1 (p (a d).2)
    have w : oblique.incoming z ≤ 0 := le_of_not_gt fun d => h.2 (q (b d).2)
    unfold fromAbove
    linarith only [v,w,flag_le vacantUp z]
  simpa [flag,h] using u.2 f

theorem side_discount : ∀ᶠ z in bulk, fromSide z + flag vacantSide z ≤ 1 := by
  filter_upwards [side_bound,(opposite flat).endpoints,(opposite tilt).endpoints,
    (other flat).via erased_miss,(other tilt).via erased_miss] with z u a b p q
  by_cases h : vacantSide z
  · have v : (opposite flat).due z ≤ 0 := le_of_not_gt fun d => h.1 (p (a d).2)
    have w : (opposite tilt).due z ≤ 0 := le_of_not_gt fun d => h.2 (q (b d).2)
    unfold fromSide
    linarith only [v,w,flag_le vacantSide z]
  simpa [flag,h] using u

theorem high_discount : ∀ᶠ z in bulk, (opposite high).due z + flag vacantHigh z ≤ 1 := by
  filter_upwards [(opposite high).upper_one (by decide),(opposite high).endpoints,
    (other high).via erased_miss] with z u a p
  by_cases h : vacantHigh z
  · have v : (opposite high).due z ≤ 0 := le_of_not_gt fun d => h (p (a d).2)
    linarith only [v,flag_le vacantHigh z]
  simpa [flag,h] using u

theorem shift_bound : ∀ᶠ z in bulk, ¬F z →
    ¬erased (below.go z) → ¬erased (slant.go z) → load z + absent z ≤ 3 := by
  filter_upwards [no_forward,up_discount,side_discount,high_discount] with z t a b c u v w
  unfold absent
  linarith only [t v w,a u,b,c]

end Bond
end Scene
end
end HP3D.Profile
