module

public import HP3D.IsolatedPrice

/-! Five ways to force the first pair of a maximal even streak. Work backwards from its last position. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace EvenRun
open Run Terminal Trade

inductive Kind | safe | head | free | bypassed | lifted deriving DecidableEq

abbrev Code := Bool × Kind × Bool
def kinds : Finset Kind := {.safe,.head,.free,.bypassed,.lifted}
def codes : Finset Code := (univ ×ˢ kinds ×ˢ univ).filter (fun c =>
  (c.1 = false → c.2.1 = .bypassed ∨ c.2.1 = .lifted) ∧
  (c.1 = true → c.2.1 = .safe → c.2.2 = true))

theorem size : codes.card = 13 := by decide +kernel

abbrev p (z : Scene) := before.go z
abbrev pp (z : Scene) := p (p z)
abbrev ppp (z : Scene) := p (pp z)
def onset (k : Kind) (z : Scene) : Prop :=
  match k with
  | .safe => F z ∧ Y (low z)
  | .head => F z ∧ F (low z) ∧ M (low (low z))
  | .free => D (p z) ∧ ¬M (low (p z))
  | .bypassed => bypass (p z)
  | .lifted => lift (p z)

def kind (z : Scene) : Kind :=
  if F z then (if F (low z) then .head else .safe) else
  if T (low (p z)) then .bypassed else if F (low (p z)) then .lifted else .free

theorem start_key : ∀ᶠ z in bulk, ∀ k, onset k z → k = kind z := by
  filter_upwards [first_iff,before.via (below.via fresh_info)] with z a f k h
  cases k with
  | safe => simp [kind,h.1,(safe_iff.mp h.2).2.1]
  | head => simp [kind,h.1,h.2.1]
  | free =>
    have d : ¬F z := fun b => (a.mp b).2 h.1
    have y : ¬T (low (p z)) := fun t => h.2 (f t).1
    have m : ¬F (low (p z)) := fun t => h.2 (reserve (F_info t).1)
    simp [kind,d,y,m]
  | bypassed =>
    have d : ¬F z := fun b => (a.mp b).2 (F_info h.1).1
    simp [kind,d,h.2]
  | lifted =>
    have d : ¬F z := fun b => (a.mp b).2 (F_info h.1).1
    have y := (wall_iff.mp (F_info h.2.1).2.1).2
    simp [kind,d,y,h.2.1]

theorem first_pair : ∀ᶠ z in bulk, D z → M (low z) → D (next z) →
    ∀ k, onset k z → erased z := by
  filter_upwards [safe_target,Isolated.starts,before.via blocked_after,late_iff,alternate,
    before.via causes,before.via erase_iff] with z a b t u v c e d m r k h
  have y (l : F (p z)) (g : canceled (p z)) : erased z :=
    (v (u.mpr ⟨d,(F_info l).1⟩) m).mpr (fun w => (e.mp w).1.2 g)
  cases k with
  | safe => exact a h.1 h.2
  | head => exact b h.1 r h.2.1 h.2.2
  | free => exact (v (u.mpr ⟨d,h.1⟩) m).mpr (mt t h.2)
  | bypassed => exact y h.1 (c.mpr (.inl h))
  | lifted => exact y h.1 (c.mpr (.inr (.inl h)))

end EvenRun
end Scene
end
end HP3D.Profile
