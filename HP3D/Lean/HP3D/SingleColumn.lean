module

public import HP3D.UnusedSwap

/-! The original single on a fresh column keeps its base. The shifted prefix may still use the entire upper ray. -/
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

theorem fresh_home : ∀ᶠ z in bulk, T z → ∀ i, At z i → (lineAt z).free i top := by
  filter_upwards [interior] with z g h i u
  apply (Release.changeAt z.fits (Endcap.policy z.fits) z.i.1).free_remains
  exact is_free z.fits (index_ok g).1 (inner_ok g).1 u.1 u.2 (.inr (.inl ⟨rfl,h⟩))

theorem suppressed (q : Event) : ∀ᶠ z in bulk, intact q z → ∀ i, At z i →
    (lineAt z).mode i = Mode.stay ∧ ¬swaps q z.fits z.i.1 i := by
  filter_upwards [interior,Terminal.returned] with z g r h i a
  have n : ¬Endcap.extension z.fits z.i.1 z.i.2 :=
    fun e => h.2.1 (r.mp ⟨h.1,.inl e⟩).2
  have b := (Endcap.used z.fits (index_ok g).1 i).mpr
    ⟨(Release.paired_at z.fits a.1 a.2).mp h.1.1,by rwa [a.2]⟩
  rw [Line.used,Bool.and_eq_true,Line.deniedAt,Bool.and_eq_true,decide_eq_true_eq] at b
  exact ⟨b.1.2,fun t => h.2.2 (sends a t)⟩

theorem no_incoming : ∀ᶠ z in bulk, M (low z) → ∀ i, At z i →
    ¬(lineAt z).abroad (i+1) (-1) top := by
  filter_upwards [ahead.via no_previous,right_step,ahead_eq,forward,below.via previous_next]
    with z e u k l b h i g
  have v : M (p (low (next z))) := by
    rw [show low (next z) = next (low z) from l,show p (next (low z)) = low z from b]
    exact h
  have w := e (.inl v) (i+1) (u i g)
  simp only [lineAt,Move.go,k.1] at w
  rintro ⟨_,⟨a,_⟩|⟨_,a|a⟩⟩
  · norm_num at a
  · exact w.1 a
  exact w.2 a.1

theorem high_free {q : Event} (v : Suitable q) : ∀ᶠ z in bulk,
    intact q z → T (low z) → space q z (0,1) top := by
  filter_upwards [suppressed q,no_incoming,here,below.via here,below.via interior,
    below.via fresh_home,at_low] with z b d a e g y u h p
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := e
  have l := u i r j s
  have x := b h i r
  have t : ¬(lineAt z).abroad i 0 top := fun o => o.1 x.1
  have w := free_exterior (permits v.feasible z.fits) l (index_ok g).1
    (show top ≠ center by decide) x.2
    (fun _ _ c => unclaimed l (by decide) (y p j s) t (d (Release.fresh_reserved p) i r) c)
  rw [← l.2,r.place] at w
  exact w

end Assembly
end Scene
end
end HP3D.Profile
