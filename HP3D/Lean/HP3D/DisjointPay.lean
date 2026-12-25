module

public import HP3D.Donors

/-! A disjoint partition splits both the rewards and the possible lost credits. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def Split (p a b : Event) :=
  ∀ᶠ z in bulk, (p z ↔ a z ∨ b z) ∧ (a z → ¬b z)

namespace Split
variable {p a b : Event} (h : Split p a b)
include h

theorem right (q : Event) :
    Split (restrict p q) (restrict a q) (restrict b q) := by
  filter_upwards [h] with z d
  simp only [restrict,d.1,or_and_right]
  exact ⟨trivial,fun x y => d.2 x.1 y.1⟩

theorem atMove (m : Move) (q : Event) :
    Split (meet m p q) (meet m a q) (meet m b q) :=
  h.right (fun z => q (m.go z))

variable (L : Limit)

theorem count : prob L p = prob L a + prob L b := by
  unfold prob
  rw [← add L (Fixed.flag a) (Fixed.flag b)]
  apply congr L (Fixed.flag _) ((Fixed.flag _).add (Fixed.flag _))
  filter_upwards [h] with z d
  by_cases e : a z
  · simp [flag,d.1,e,d.2 e]
  simp [flag,d.1,e]

open Way

theorem value : net L p = net L a + net L b := by
  unfold net gross debit
  rw [h.count L,(h.right S).count L,(h.atMove below.inverse F).count L,
    ((h.right S).atMove below.inverse F).count L,(h.atMove slant.inverse F).count L,
    (h.atMove (other flat) loose).count L,(h.atMove (other tilt) loose).count L,
    (h.atMove (other high) loose).count L]
  ring

end Split

theorem change_net (L : Limit) :
    net L change = net L lift + net L (hand false) + net L (hand true) + net L fill := by
  let u : Event := fun z => pass z ∨ fill z
  have a : Split change lift u := by
    filter_upwards [distinct_changes] with z d
    exact ⟨Iff.rfl,fun t h => h.elim (d.1 t) (d.2.2 t)⟩
  have b : Split u pass fill := by
    filter_upwards [distinct_changes] with z d
    exact ⟨Iff.rfl,d.2.1⟩
  have c : Split pass (hand false) (hand true) := hands
  rw [a.value L,b.value L,c.value L]
  ring

end Scene
end
end HP3D.Profile
