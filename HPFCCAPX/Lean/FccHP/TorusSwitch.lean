module

public import FccHP.TorusCount

/-! Label sides from the down face. A surviving up neighbor gives
an internal edge, and its absence gives an exposed side. -/
@[expose] public section
namespace FccHP.Torus

variable {U V : Point → Prop}

def InternalCover (U V : Point → Prop) := ∀ p, down p → ∀ s, up (across p s) →
  (U (across p s) ↔ ¬ V p)

theorem intact_sides : Intact U V ↔ InternalCover U V := by
  constructor
  · intro h p _ s a
    have t : U (across p s) ↔ ¬ V (opposite (across p s) s) := by
      obtain ⟨l,m,n⟩ := h _ a
      unfold opposite
      split
      · exact l
      split
      · exact m
      · exact n
    rw [opposite_across] at t
    exact t
  · intro h p a
    have all (s : Side) : U p ↔ ¬ V (opposite p s) := by
      have q := h _ (opposite_alive a s) s
      rw [across_opposite] at q
      exact q a
    refine ⟨?_,?_,?_⟩
    · simpa [opposite] using all 0
    · simpa [opposite] using all 1
    · simpa [opposite] using all 2

theorem switch : InternalCover U V ↔ Uniform U V := intact_sides.symm.trans exact_phase

theorem rim_value (h : InternalCover U V) {p : Point} {s : Side} (a : rim p s) :
    V p ↔ V (0,2) := propagation (intact_sides.mpr h).constant a.1

end FccHP.Torus
