module

public import HP3D.StripNine

/-! A paid strip estimate with denominator 200 gives an actual fold for every finite gap list. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Affine

theorem finite_fold {i : ℕ} (d : (invoice i).d = 200) (e : Paid i) :
    ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (budget D a) p,
      (invoice i).raw (flags a) ≤
        200 * ((u.route.toRoute.walk u.span).score : ℤ) + C := by
  obtain ⟨D,K,credit⟩ := e
  refine ⟨D,222600+21200*D+K,fun a => ?_⟩
  obtain ⟨v,g,h⟩ := credit (flags a)
  obtain ⟨p,u,t⟩ := attained D a
  refine ⟨p,u,?_⟩
  have bound := g.bound (le_refl D)
  rw [walk_hits,t]
  rw [Invoice.ask,d,flags_count,show (flags a).length=a.length by simp [flags]] at h
  omega

theorem burst_finite (e : Paid 3) :
    ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (budget D a) p,
      742*(a.length:ℤ) - 1570*hits g5 (flags a) + 1340*hits r5 (flags a) +
        1530*hits t5 (flags a) ≤ 200*((u.route.toRoute.walk u.span).score:ℤ) + C := by
  obtain ⟨D,C,h⟩ := finite_fold rfl e
  refine ⟨D,C,fun a => ?_⟩
  obtain ⟨p,u,b⟩ := h a
  refine ⟨p,u,?_⟩
  rw [Invoice.raw,show (flags a).length=a.length by simp [flags]] at b
  simp only [invoice,total] at b
  omega

end Affine

end Detour.Library
end HP3D.Profile.Runs.Strip
