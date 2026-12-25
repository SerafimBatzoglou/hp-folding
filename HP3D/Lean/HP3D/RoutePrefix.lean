module

public import HP3D.OrdinaryPermits

/-! An induction in scan order passes a certified base to the final request. The last request need not itself have a free target. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

def routed (q : Event) (z : Scene) (w : Role) :=
  ∀ i, At z i → Chain z.s (jobs q z) (ink z.s z.a z.r) z.i.1 i w

def fed (q : Event) (z : Scene) := ∃ w, w.relay ∧ routed q (p z) w

theorem continue_at (q : Event) : ∀ᶠ z in bulk, fed q z →
    ∀ w : Role, w.needs → fits q z w → routed q z w := by
  filter_upwards [before.via here,before.via right_step,next_previous,before_eq]
    with z a b e t m w d h i g
  obtain ⟨j,u⟩ := a
  have x := b j u
  rw [show next (before.go z) = z from e] at x
  obtain rfl := g.unique x
  obtain ⟨r,v,l⟩ := m
  have y := l j u
  simp only [p,Move.go,jobs,t.1] at y
  exact y.along v (h _ g) d

def Prefix (n : ℕ) (z : Scene) :=
  prefixAt (n+2) z ∧ (∀ i < n+2, ¬M (back i (p (low z)))) ∧
    ¬D (above (back (n+1) z))

theorem prefix_reduce (n : ℕ) : ∀ᶠ z in bulk, Prefix (n+1) z →
    Prefix n (p z) ∧ transit (p z) ∧ D (next (p z)) := by
  filter_upwards [Run.backward,before.via late_iff,next_previous] with z b e u h
  have l : low (p z) = p (low z) := b
  refine ⟨⟨⟨fun i d => h.1.1 (i+1) (by omega),h.1.2⟩,?_,h.2.2⟩,
    ⟨e.mpr ⟨h.1.1 1 (by omega),h.1.1 2 (by omega)⟩,?_,?_⟩,?_⟩
  · rw [l]
    exact fun i d => h.2.1 (i+1) (by omega)
  · rw [l]; exact h.2.1 0 (by omega)
  · rw [l]; exact h.2.1 1 (by omega)
  rw [show next (p z) = z from u]
  exact h.1.1 0 (by omega)

variable {q : Event} (v : Suitable q)
include v
theorem along (n : ℕ) : ∀ᶠ z in bulk, Prefix n z → fed q z := by
  induction n with
  | zero =>
    filter_upwards [Run.backward,before.via (start v)] with z t a h
    have d : launch (p z) := by
      refine ⟨⟨h.1.2,?_,?_⟩,h.2.2⟩ <;> rw [show low (p z) = p (low z) from t]
      · exact h.2.1 0 (by decide)
      exact h.2.1 1 (by decide)
    exact ⟨.start,.inl rfl,fun i g => .start (a d i g)⟩
  | succ n ih =>
    filter_upwards [prefix_reduce n,before.via ih,before.via (pass v),before.via (continue_at q)]
      with z a b d e h
    obtain ⟨u,t,w⟩ := a h
    exact ⟨.pass,.inr rfl,e (b u) .pass (.inl rfl) (d t w)⟩

theorem feed : ∀ᶠ z in bulk, ∀ n ∈ depths, prefixAt n z →
    (∀ i < n, ¬M (back i (p (low z)))) → ¬D (above (back (n-1) z)) → fed q z := by
  apply uniform
  intro n g
  have a := (range_depth g).1
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  filter_upwards [along v d] with z t b e r
  exact t ⟨b,e,r⟩

end Assembly
end Scene
end
end HP3D.Profile
