module

public import HP3D.RunWindow

/-! The three CASCADE tests. Depths two through four only allow source runs of length one or three. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Transfer
open Run Terminal Trade EvenRun Extension

def upstream (n : ℕ) := negated (earlierAt (n-1) missed)
def fourRun := bothAt Run.third (previous (previous (previous firstD)))
def source (n : ℕ) := bothAt missed (bothAt oneNext (bothAt
  (negated (previous firstD)) (bothAt (negated fourRun) (upstream n))))
def middleAt (n : ℕ) := bothAt (prefixD n)
  (bothAt oneNext (negated (after (after missed))))
def farAt (n : ℕ) := bothAt (allOf (n+1) empty) (after empty)

def branch (n : ℕ) := triple 0 0 (source n) (middleAt n) (farAt n)
def event := family depths branch

structure Pattern (n : ℕ) (z : Scene) : Prop where
  bound : n ∈ depths
  active : D z
  partner : S z
  prior : ¬F (p z)
  above : ¬D (back (n-1) z)
  middle : prefixAt n (low z)
  single : S (low z)
  beyond : ¬D (next (next (low z)))
  far : ∀ i < n+1, ¬M (back i (low (low z)))
  last : ¬M (next (low (low z)))

theorem up_read (n : ℕ) : ∀ᶠ z in bulk, sees (upstream n) z ↔ ¬D (back (n-1) z) := by
  filter_upwards [back_test (n-1)] with z u
  rw [upstream,signal_not,u]

theorem far_read (n : ℕ) : ∀ᶠ z in bulk, sees (farAt n) z ↔
    (∀ i < n+1, ¬M (back i z)) ∧ ¬M (next z) := by
  filter_upwards [all_test (n+1),next_test] with z u v
  simp only [farAt,signal_and,u,← v,empty,signal_not]

theorem decode : ∀ᶠ z in bulk, ∀ n ∈ depths, branch n z → Pattern n z := by
  apply uniform
  intro n h
  filter_upwards [pre,up_read n,below.via (prefix_test n),below.via next_test,
    below.via (ahead.via next_test),below.via (below.via (far_read n)),below.combine below]
    with z e t a b c d w g
  change low (low z) = (same 2 0).go z at w
  change sees (source n) z ∧ sees (middleAt n) (low z) ∧ sees (farAt n) ((same 2 0).go z) at g
  obtain ⟨r,s,l⟩ := g
  rw [source,signal_and,signal_and,signal_and,signal_not,e,signal_and,t] at r
  rw [middleAt,signal_and,a,signal_and,signal_not,← b,← c] at s
  rw [← w,d] at l
  exact ⟨h,r.1,r.2.1,r.2.2.1,r.2.2.2.2,s.1,s.2.1,s.2.2,l.1,l.2⟩

theorem shapes : ∀ᶠ z in bulk, ∀ n, Pattern n z →
    F z ∨ (n = 4 ∧ D (p z) ∧ F (pp z)) := by
  filter_upwards [first_iff,before.via first_iff,before.via (before.via first_iff)]
    with z a b c n h
  by_cases g : D (p z)
  · have d : D (pp z) := by
      by_contra v
      exact h.prior (b.mpr ⟨g,v⟩)
    have u := h.above
    have m := h.bound
    simp only [depths,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact (u g).elim
    · exact (u d).elim
    exact .inr ⟨rfl,g,c.mpr ⟨d,u⟩⟩
  exact .inl (a.mpr ⟨h.active,g⟩)

end Transfer
end Scene
end
end HP3D.Profile
