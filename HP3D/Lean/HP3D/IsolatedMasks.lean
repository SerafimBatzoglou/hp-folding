module

public import HP3D.DisjointTests

/-! The four source masks, nine live target masks and two possible guard locations of CASCADE Section 1. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Isolated
open Run Terminal Trade

abbrev Code := Bool × Bool × Fin 3
def codes : Finset Code := univ.filter (fun c =>
  (c.1 = true ∨ c.2.1 = true ∨ c.2.2 ≠ 0) ∧ (c.1 = true → c.2.2 ≠ 1))

theorem size : codes.card = 9 := by decide +kernel

def choose (late : Bool) (f g : Prop) : Fin 3 :=
  if f then 2 else if late = false ∧ g then 1 else 0

def source (c : Code) : Test := fun a i => decide (
  missed a (i-1) ∧ missed a i ∧ c.1 = missed a (i-1-1) ∧ c.2.1 = missed a (i+1))

def host (c : Code) : Test := fun a i => decide (
  reserved a (i-1) ∧ positive a i ∧
    (c.2.1 = true → ¬reserved a (i+1)) ∧
    (c.1 = true → ¬reserved a (i-1-1)) ∧
    (c.1 = false → Release.safePos a (i-1) ∨ firstD a (i-1)) ∧
    c.2.2 = choose c.1 (firstD a i) (firstD a (i-1)))

def watch := bothAt reserved (negated Release.safePos)
def check (j : Fin 3) (z : Scene) :=
  (j = 1 → M (low (Trade.prev z))) ∧ (j = 2 → sees watch (low z))

def branch (c : Code) (z : Scene) :=
  sees (source c) z ∧ sees (host c) (low z) ∧ check c.2.2 (low z)

def key (z : Scene) : Code :=
  let b := decide (D (Trade.prev (Trade.prev z)))
  (b,decide (D (next z)),choose b (F (low z)) (F (Trade.prev (low z))))

theorem back_two : ∀ᶠ z in bulk, ∀ f : Test,
    sees f (Trade.prev (Trade.prev z)) ↔ sees (previous (previous f)) z := by
  filter_upwards [previous_test,before.via previous_test] with z a b f
  unfold Trade.prev
  rw [b,a]; rfl

theorem src : ∀ᶠ z in bulk, ∀ c, sees (source c) z ↔
    D (Trade.prev z) ∧ D z ∧ c.1 = decide (D (Trade.prev (Trade.prev z))) ∧
      c.2.1 = decide (D (next z)) := by
  filter_upwards [previous_test,back_two,next_test] with z p b n c
  rw [D,b]
  simp only [Trade.prev,next,p,n]
  simp only [read_test,source,decide_eq_true_eq,previous,after,Bool.decide_eq_true]

theorem dst : ∀ᶠ z in bulk, ∀ c, sees (host c) z ↔
    M (Trade.prev z) ∧ sees positive z ∧
    (c.2.1 = true → ¬M (next z)) ∧ (c.1 = true → ¬M (Trade.prev (Trade.prev z))) ∧
    (c.1 = false → Y (Trade.prev z) ∨ F (Trade.prev z)) ∧
    c.2.2 = choose c.1 (F z) (F (Trade.prev z)) := by
  filter_upwards [previous_test,back_two,next_test] with z p b n c
  simp only [M,Y,F,b,Trade.prev,next,p,n,read_test,host,decide_eq_true_eq,after]
  rfl

end Isolated
end Scene
end
end HP3D.Profile
