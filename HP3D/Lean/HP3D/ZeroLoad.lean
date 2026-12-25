module

public import HP3D.ZeroTarget

/-! A final zero and its predecessor are both protected. Neither can receive an outgoing charge. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Terminal
open Run

open Bond Way

theorem protected_slot : ∀ᶠ z in bulk, sees finalSlot z →
    ¬D z ∧ ¬D (before.go z) ∧ ¬T z := by
  filter_upwards [slot_iff,before.via next_safe,before.undo] with z v n w h
  have p := (v.mp h).2.1
  change ahead.go (before.go z) = z at w
  refine ⟨?_,fun e => p (safe_iff.mp (w ▸ n e)).1,?_⟩
  · intro d
    rw [D,read_test,missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq] at d
    apply p
    rw [read_test,positive,decide_eq_true_eq]; omega
  intro t
  rw [T,read_test,fresh,Bool.and_eq_true,decide_eq_true_eq] at t
  apply p
  rw [read_test,positive,decide_eq_true_eq]; omega

theorem zero_bound : ∀ᶠ z in bulk, lastZero z → ¬F z → load z ≤ 4 := by
  filter_upwards [below.via protected_slot,after_below,direct.endpoints,oblique.endpoints,
    below.via erased_miss,slant.via erased_miss,direct.incoming_start,oblique.incoming_start]
    with z g r e u v m d b h a
  obtain ⟨l,f,t⟩ := g h.2.1
  rw [r] at f
  have j : direct.due z ≤ 0 := le_of_not_gt fun w => l (v (e w).2)
  have y : oblique.due z ≤ 0 := le_of_not_gt fun w => f (m (u w).2)
  have p (w : Way) : due (Bond.opposite w) z ≤ 1 := by
    rw [(Bond.opposite w).noninitial (fun v => a v.1)]
    exact flag_le ..
  have k : due (Bond.opposite high) z = 0 := by
    rw [(Bond.opposite high).noninitial (fun v => a v.1)]
    exact flag_off (fun v => ((v.2 rfl).1).elim a t)
  unfold load
  linarith only [j,y,k,d a,b a,p flat,p tilt]

theorem zero_head : ∀ᶠ z in bulk, lastZero z → F z → canceled z := by
  filter_upwards [zero_iff,causes] with z e c t f
  rcases (e.mp t).2.2.2 with b|b
  · exact c.mpr (.inr (.inl ⟨f,b⟩))
  exact c.mpr (.inr (.inr (.inl ⟨f,b⟩)))

end Terminal
end Scene
end
end HP3D.Profile
