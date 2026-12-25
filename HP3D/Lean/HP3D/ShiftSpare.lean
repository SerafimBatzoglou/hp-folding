module

public import HP3D.SingleColumn

/-! With a long partner the suppressed exchange is of the transverse kind. Its entire spare is available for the resumed route. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

open Tier
theorem remote_step : ∀ᶠ z in bulk, D z → ¬M (low z) → ∀ i, At z i →
    (lineAt z).mode i ≠ Mode.stay := by
  filter_upwards [Exchange.no_denial,blocked_iff,asking_at,interior] with z a b c v d h i g e
  apply a (fun q => h (b.mp q).2) i g.1 g.2
  rw [Line.deniedAt,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,e⟩
  change (line z.fits (Endcap.policy z.fits) z.i.1).miss i = true
  rw [Line.miss,sized z.fits _ (index_ok v).1,at_row z.fits _ (index_ok v).1]
  exact (c _ g).mpr d

theorem qualify : ∀ᶠ z in bulk, ∀ c, Bypass.Pattern c z → c.2 = true →
    Exchange.event z ∧ ∀ i, At z i → Swap.remote z.fits z.i.1 i := by
  filter_upwards [late_iff,mid_iff,ahead.via remote_step,right_step,ahead_eq,forward]
    with z l m a u t b c h e
  obtain ⟨d,f⟩ := h.longer e
  have p := Bypass.first_empty h
  have g : Exchange.guard (low z) := ⟨h.single,fun w => (p (Run.reserve w)).elim⟩
  refine ⟨⟨g,.inl ⟨m.mpr ⟨l.mpr (prefix_pair h.bound h.start),d⟩,f⟩⟩,?_⟩
  intro i r
  have w := a d (by rw [low,b]; exact f) (i+1) (u i r)
  simp only [lineAt,Move.go,t.1] at w
  exact w

theorem long_space {q : Event} (v : Suitable q) : ∀ᶠ z in bulk, intact q z →
    ∀ c, Bypass.Pattern c z → c.2 = true →
    space q z 0 center ∧ ∀ t, t ≠ center → space q z (1,1) t := by
  filter_upwards [qualify,Exchange.ready,suppressed q] with z b a d r c h e
  obtain ⟨m,u⟩ := b c h e
  obtain ⟨i,y,f⟩ := (a m r.1).pair
  have j : At z i := ⟨f.index,y⟩
  have l := (d r i j).2
  have k := permits v.feasible z.fits
  simp only [space,add_zero,← j.place]
  exact ⟨central_free k f l,fun _ n => spare_free k f l (u i j) n⟩

end Assembly
end Scene
end
end HP3D.Profile
