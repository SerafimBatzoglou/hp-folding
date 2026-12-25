module

public import HP3D.TransferRate

/-! Shift a run prefix onto free columns. The sole failure can have a single or an unmatched long partner. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Bypass
open Run Terminal Trade EvenRun Extension Transfer Way

abbrev Code := ℕ × Bool
def codes : Finset Code := depths ×ˢ univ
def request (c : Code) := bothAt (prefixD c.1) (if c.2 then after missed else oneNext)
def slots (n : ℕ) := bothAt Exchange.unitGap (previous (allOf n empty))
def availableAt (c : Code) := if c.2 then bothAt (slots c.1) (after empty) else slots c.1

def pair (c : Code) := meet below (sees (request c)) (sees (availableAt c))
def opportunity (c : Code) := meet below.inverse (pair c) (sees (upstream c.1))
def event := family codes opportunity

structure Pattern (c : Code) (z : Scene) : Prop where
  bound : c.1 ∈ depths
  start : prefixAt c.1 z
  above : ¬D (back (c.1-1) (below.inverse.go z))
  single : Exchange.Single (low z)
  free : ∀ i < c.1, ¬M (back i (p (low z)))
  short : c.2 = false → S z
  longer : c.2 = true → D (next z) ∧ ¬M (next (low z))

theorem slots_read (n : ℕ) : ∀ᶠ z in bulk, sees (slots n) z ↔
    Exchange.Single z ∧ ∀ i < n, ¬M (back i (p z)) := by
  filter_upwards [pre,before.via (all_test n)] with z a b
  simp only [slots,signal_and,a,b,empty,signal_not]

theorem decode : ∀ᶠ z in bulk, ∀ c ∈ codes, opportunity c z → Pattern c z := by
  apply uniform
  intro c h
  filter_upwards [prefix_test c.1,below.inverse.via (up_read (c.1)),below.via (slots_read c.1),
    next_test,below.via next_test] with z a b u t v g
  obtain ⟨⟨d,e⟩,w⟩ := g
  rw [request,signal_and,a] at d
  rw [b] at w
  cases j : c.2
  · rw [availableAt,ite_eq_right (by simp [j]),u] at e
    exact ⟨(mem_product.mp h).1,d.1,w,e.1,e.2,fun _ => by simpa [j] using d.2,by simp [j]⟩
  rw [availableAt,ite_eq_left j,signal_and,u,← v,empty,signal_not] at e
  refine ⟨(mem_product.mp h).1,d.1,w,e.1.1,e.1.2,by simp [j],fun _ => ⟨?_,e.2⟩⟩
  rw [next,D,t]
  simpa [j] using d.2

theorem first_empty {z : Scene} {c : Code} (h : Pattern c z) : ¬M (p (low z)) :=
  h.free 0 (by have u := (range_depth h.bound).1; omega)

theorem head : ∀ᶠ z in bulk, T z ↔ Exchange.Single z ∧ ¬M (p z) := by
  filter_upwards [pre] with z e
  change sees (bothAt Exchange.unitGap (previous empty)) z ↔ _
  rw [signal_and,e,empty,signal_not]

end Bypass
end Scene
end
end HP3D.Profile
