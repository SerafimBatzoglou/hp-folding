module

public import HP3D.UpgradePrice

/-! Any family of simultaneous shifts satisfying the finite tests gives the revised limiting budget. Only selected exchanges are counted. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Extension
open Terminal

def combined (p : Event) (z : Scene) := restored z ∨ p z
def edges (q : Event) (z : Scene) := 4*flag q z
def activeSet (q : Event) {s : Slide} {a : Gaps} {n : ℕ} (h : n+s.len ≤ a.length) :=
  s.grid.filter (fun i => q ⟨s,a,n,h,i⟩)

def schedules (p q : Event) := ∀ (s : Slide) (a : Gaps) (n : ℕ) (h : n+s.len ≤ a.length),
  ∃ r : Relay.Schedule, Relay.Valid s a n r (Swap.chart h (Swap.jobs s (activeSet q h))) ∧
    ∀ i : Ix, Relay.restored s r i ↔ p ⟨s,a,n,h,i⟩

variable {p q : Event}

theorem physical (v : schedules p q) (d : ∀ z, p z → erased z)
    (g : ∀ z, q z → Terminal.feasible z) : Extra (combined p) (edges q) := by
  intro s a n h
  obtain ⟨r,m,t⟩ := v s a n h
  have u : ∀ i ∈ activeSet q h, Swap.Ready h i := fun i b =>
    g ⟨s,a,n,h,i⟩ (mem_filter.mp b).2
  have f : ∀ i ∈ s.grid, Relay.restored s r i → Release.removed h i :=
    fun i _ e => .inr (d ⟨s,a,n,h,i⟩ ((t i).mp e))
  have y : Relay.joint h (Relay.restored s r) = (fun i => combined p ⟨s,a,n,h,i⟩) := by
    funext i
    rw [Relay.joint,t]
    rfl
  have b := Relay.earns h u m f
  rw [y] at b
  refine ⟨_,?_,b⟩
  simp only [activeSet,edges,flag,card_filter,Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,mul_sum]
  exact le_rfl

theorem untouched : ∀ᶠ z in bulk, ¬p z → (q z ↔ Trade.tapped z) →
    cost (combined p) z ≤ budget (combined p) (edges q) z := by
  filter_upwards [EvenRun.charged] with z e d h
  have u := (old z).trans e
  unfold cost budget Trade.income funds edges Revision.savedCost Endcap.saving Revision.mask
    Bond.gate at *
  simp only [combined,d,or_false,flag,h] at *
  exact u

end Extension
end Scene
end
end HP3D.Profile
