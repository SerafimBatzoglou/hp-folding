module

public import HP3D.SixLevels

/-! The sample assumptions produce a paid, physically routed half for every supplied bid. The remaining error depends on the sizes only. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

open MaskRows
variable {t : Sample} {B L P W w s u v r m : ℕ} {f : Bool} {b : Gaps}
  {δ : ℝ} {ρ : Bool → ℝ} {F : FaceRows (Fin t.n) t}

def Realized (F : FaceRows (Fin t.n) t) (b : Gaps) (f : Bool)
    (u v r m s W w : ℕ) (δ : ℝ) :=
  ∃ (I : Finset (Fin t.n)) (a : Fin t.n → Fin s) (k : Fin t.n → ℕ),
    I.card+1=t.n ∧ Prism.Fits w t.n f F a ∧
    Prism.Accounted F a k (Prism.goal F I u v r m s W (bottom f t.n) (top f t.n) δ) ∧
    Half t.n f b (turns F) ((Prism.place w f).carry (F.pool a)) (Prism.amount F k)

theorem Setup.realize (h : Setup F f B L P W w s b)
    (g : ∀ i, Accurate t i (ρ i) δ) (p : 9 ≤ δ*t.span)
    (a : BoardBound t r m δ) (u v : ℕ) : Realized F b f u v r m s W w δ := by
  obtain ⟨I,j,c,d⟩ := h.neighbors
  have z := h.scale.shifts
  have : NeZero s := ⟨by omega⟩
  have y := funded h.rect h.ready (fun i => by rw [h.length]; exact h.scale.long)
    g z (p.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (g false).tol.le))
    d a u v
  obtain ⟨x,k,o⟩ := Prism.account_for d h.ready y
  have t' := h.fits x
  exact ⟨I,x,k,c,t',o,traverse t' o.1 t.pos (h.slots.traverses t' h.scale.high)⟩

end Sweep
end

end Tiles

end HP3D.Profile.Runs
