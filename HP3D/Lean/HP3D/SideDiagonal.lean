module

public import HP3D.SideObligations

/-! A positive diagonal with a single partner at its target needs two initial single partners. Removing the target tip can only restore the old diagonal refund. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

theorem zero_skew {W : Finset Ix} {x y : Ix}
    (e : upper y = old x) (d : y ∈ W) (n : x ∉ W) : Fund.capacity W x y ≤ 0 := by
  simp [Fund.capacity,Fund.spent,d,n,e,Fund.relocated,Fund.original]
  split <;> norm_num

theorem two_initial : ∀ᶠ z in bulk, 0 < oblique.due z →
    S (slant.go z) → F₁ z ∧ F₁ (slant.go z) := by
  filter_upwards [oblique.endpoints,oblique.covered,slant_eq,interior,bill slant,saved,
    slant.via saved] with z a b e g u d m h t
  have y : F z ∧ F (slant.go z) := by
    by_contra q
    rw [oblique.noninitial q,flag_off (show ¬oblique.eligible z from fun r => r.2.2 t)] at h
    exact (lt_irrefl _) h
  obtain ⟨x,r⟩ := a h
  have v : S z := by
    by_contra w
    have j : 0 < fare slant z := h.trans_le b
    rw [u x r] at j
    have l : upper (slant.go z).i = old z.i := by simp only [Move.go,e,Fund.diag_eq g]
    exact (not_le_of_gt j) (zero_skew l (m.mpr ⟨r,t⟩) fun c => w (d.mp c).2)
  exact ⟨F₁_iff.mpr ⟨y.1,v⟩,F₁_iff.mpr ⟨y.2,t⟩⟩

variable (p j : Event)
theorem diagonal (v : sound j) : ∀ᶠ z in bulk, 0 < oblique.due z →
    ¬p z → ¬p (slant.go z) → oblique.due z ≤ kept p j oblique z := by
  filter_upwards [cap p j oblique,memW p j,slant.via (memW p j),slant_eq,interior,
    two_initial,oblique.endpoints,v,oblique.upper_one (by decide)] with z c m n e g t a u b d x y
  rw [c d x y]
  apply b.trans
  have l : z.i ∈ W p j z ∨ (slant.go z).i ∉ W p j z := by
    by_cases f : S (slant.go z)
    · obtain ⟨i,r⟩ := t d f
      have q : ¬j z := fun s => (u s).2 i |>.2 r (a d).2
      exact .inl (m.mpr ⟨(a d).1,(F₁_iff.mp i).2,x,q⟩)
    exact .inr fun h => f (n.mp h).2.1
  simp only [step,Move.go,e] at l ⊢
  exact Fund.diag_bound _ g l

theorem across (w : Way) : ∀ᶠ z in bulk, 0 < (Bond.opposite w).due z →
    ¬p z → ¬p ((other w).go z) → (Bond.opposite w).due z ≤ kept p j (Bond.opposite w) z := by
  filter_upwards [cap p j (Bond.opposite w),other_eq w,deep,(Bond.opposite w).upper_one (by simp)]
    with z c y d u h a b
  rw [c h a b]
  apply u.trans
  simp only [step,Move.go,y]
  exact Fund.opposite_bound _ d w

end Side
end Scene
end
end HP3D.Profile
