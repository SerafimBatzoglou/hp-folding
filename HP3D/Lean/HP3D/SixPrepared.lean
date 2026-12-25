module

public import HP3D.SixScale

/-! A whole prepared face with the required slot and room guarantees simultaneously for every assignment. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

structure Setup {t : Sample} (F : FaceRows (Fin t.n) t) (f : Bool)
    (B L P W w s : ℕ) (b : Gaps) : Prop where
  scale : Scale t B L P W w s
  slots : Slots F f w B P b
  ready : ∀ i, Prepared (F.panel i)
  start : ∀ i, (F.panel i).x=0
  length : ∀ i, (F.panel i).len=L

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps} {F : FaceRows (Fin t.n) t}

theorem Scale.setup (h : Scale t B L P W w s) (p : Piece t f B b) :
    ∃ F : FaceRows (Fin t.n) t, Setup F f B L P W w s b := by
  choose v spec using h.panel p
  let F : FaceRows (Fin t.n) t :=
    ⟨v,fun i => level f i.val,fun _ _ e => Fin.ext (level_inj f e)⟩
  have a := h.room
  have d := h.budget
  refine ⟨F,h,⟨p.length,by omega,fun _ => rfl,?_,fun i => (spec i).2.2.2⟩,
    fun i => (spec i).1,fun i => (spec i).2.1,fun i => (spec i).2.2.1⟩
  intro i
  have y := (spec i).2.2.1
  have e := (v i).width
  have t₀ := (v i).fits
  rw [y] at t₀ e
  have g := (h.widths _ t₀).1
  rw [e] at g
  change w+t.n+7 ≤ (v i).line.len+P
  omega

theorem Setup.widths (h : Setup F f B L P W w s b) (i : Fin t.n) :
    W ≤ (F.panel i).line.len ∧ (F.panel i).line.len+s ≤ w := by
  have e := (F.panel i).fits
  rw [← (F.panel i).width,h.length]
  rw [h.length] at e
  exact h.scale.widths _ e

theorem Setup.fits (h : Setup F f B L P W w s b) (a : Fin t.n → Fin s) :
    Prism.Fits w t.n f F a := by
  refine ⟨h.start,fun i => ?_,fun i => ?_⟩
  · have := h.widths i
    have := (a i).isLt
    omega
  rw [h.slots.atLevel]
  cases f <;> simp [level,Prism.sign]

end Sweep
end

end Tiles

end HP3D.Profile.Runs
