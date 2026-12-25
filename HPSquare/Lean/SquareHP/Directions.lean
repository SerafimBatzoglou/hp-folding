module

public import SquareHP.Across
public import SquareHP.Bundle

/-! Orient a sweep in the direction required by the mobile list.
    Reversal also changes the sign of the transverse offset. -/
@[expose] public section
namespace SquareHP.Draw

def closedSpan (x z : ℤ) (a b : Ports) (R : Site → Prop) (S : Regions) :=
  ∀ r, r ≤ 4 → ∀ p, S r p → R p ∧ x ≤ p.1 ∧ p.1 ≤ z ∧
    (p.1 = x → p = a r) ∧ (p.1 = z → p = b r)

namespace Across
variable {x z y : ℤ} {n : ℕ} {R : Site → Prop}

theorem forward (u : Across x z y n R) :
    ∃ S, Bundle (eastPort x y) (eastPort z y) (fun _ => n) S ∧
      closedSpan x z (eastPort x y) (eastPort z y) R S := by
  obtain ⟨T,h⟩ := u
  have v (r : ℕ) (g : r ≤ 4) : Offset ((r:ℤ)-2) := by unfold Offset; omega
  refine ⟨fun r => T ((r:ℤ)-2),⟨fun r i => h.run _ (v r i),?_⟩,?_⟩
  · intro r i s j p a b
    have := h.unique _ (v _ i) _ (v _ j) p a b
    omega
  intro r i p a
  obtain ⟨l,w,k⟩ := h.span _ (v _ i) p a
  exact ⟨h.room _ (v _ i) p a,l,w,fun e => Prod.ext e (k (.inl e)),
    fun e => Prod.ext e (k (.inr e))⟩

theorem backward (u : Across x z y n R) :
    ∃ S, Bundle (westPort z y) (westPort x y) (fun _ => n) S ∧
      closedSpan x z (westPort x y) (westPort z y) R S := by
  obtain ⟨T,h⟩ := u
  have v (r : ℕ) (g : r ≤ 4) : Offset (-((r:ℤ)-2)) := by unfold Offset; omega
  refine ⟨fun r => T (-((r:ℤ)-2)),⟨?_,?_⟩,?_⟩
  · intro r i
    simpa only [westPort,sub_eq_add_neg] using (h.run _ (v r i)).reverse
  · intro r i s j p a b
    have := h.unique _ (v _ i) _ (v _ j) p a b
    omega
  intro r i p a
  obtain ⟨l,w,k⟩ := h.span _ (v _ i) p a
  refine ⟨h.room _ (v _ i) p a,l,w,?_,?_⟩
  · intro e
    exact Prod.ext e (by simpa only [westPort,sub_eq_add_neg] using k (.inl e))
  intro e
  exact Prod.ext e (by simpa only [westPort,sub_eq_add_neg] using k (.inr e))

end Across
end SquareHP.Draw
