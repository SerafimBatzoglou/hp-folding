module

public import HP3D.SixBracket

/-! Obtain a common frequency per emitted column. Truncate a negative mark estimate at zero only after taking the limit. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

variable {f : Bool} {t : Sample} {ρ δ : ℝ} {L : Limit}

def Stable (L : Limit) (f : Bool) (ρ : ℝ) :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ t in L.net, Smooth t f ρ δ

theorem stable {χ C : ℝ} (a : Supply L χ C) (f : Bool) :
    ∃ ρ, Stable L f ρ := by
  obtain ⟨v,h⟩ := regular_total L (proxy_continues f)
  change Regular L (report f) v at h
  have x : Regular L (fun b => Columns.span b) χ := a.regular.1
  have y : 0 < χ := by linarith only [a.dense]
  have r : v ≤ χ := by
    apply le_of_tendsto_of_tendsto h.limit x.limit
    exact Eventually.of_forall fun t => div_le_div_of_nonneg_right (report_le f _) t.len_pos.le
  let z := v/χ
  have zle : z ≤ 1 := (div_le_one y).mpr r
  have cz : v-z*χ = 0 := sub_eq_zero.mpr (div_mul_cancel₀ v y.ne').symm
  have g := h.sub (x.mul z)
  rw [cz] at g
  refine ⟨max 0 z,le_max_left _ _,max_le zero_le_one zle,fun δ p => ?_⟩
  filter_upwards [a.window,g.long (show 0 < δ/50 by positivity)] with t u d
  intro i n e b
  have w : (n:ℝ) ≤ 50*Columns.span (t.partWord i n) := by exact_mod_cast u i n e b
  have k := mul_le_mul_of_nonneg_left w p.le
  have j := d i n e b
  simp only [mul_zero,sub_zero,abs_le] at j
  have m := mul_le_mul_of_nonneg_right (le_max_right 0 z)
    (Nat.cast_nonneg (α:=ℝ) (Columns.span (t.partWord i n)))
  constructor
  · linarith only [k,j.2,m]
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _),zero_mul,max_le_iff]
  exact ⟨add_nonneg (le_max_left _ _) (by positivity),
    by linarith only [j.1,k,le_max_right (0:ℝ) (report f (t.partWord i n))]⟩

theorem Smooth.hits {x s : ℕ} (g : Smooth t f ρ δ) (a : 0 ≤ ρ) (b : ρ ≤ 1)
    (d : 0 ≤ δ) {p : Panel t} (h : Prepared p) (big : t.span+4 ≤ s)
    (fit : x+s ≤ p.line.len) :
    ρ*s ≤ rangeHits f p.line.chunks x s + 9 + δ*((s:ℝ)+4) := by
  obtain ⟨u,v,m⟩ := h.exactRow
  let w := orient p.rev (input p)
  have e : Columns.span w = p.line.len := (span_orient ..).trans p.width
  obtain ⟨l,r,q,y,j,k,n,z⟩ := frame w (show 1 ≤ s by omega) (fit.trans_eq e.symm)
  have i := (g.apply p.fits y (by omega)).2
  have t := m.kept
  change (sizes 1 w).filter active = _ at t
  rw [y] at t
  have o : max 0 (report f r) ≤ rangeHits f p.line.chunks x s + (5:ℝ) :=
    max_le (by positivity) (trimmed h.done.2.1 t j k f)
  have y₁ := mul_le_mul_of_nonneg_left
    (show (s:ℝ) ≤ Columns.span r + 4 by exact_mod_cast n) a
  have y₂ := mul_le_mul_of_nonneg_left
    (show (Columns.span r:ℝ) ≤ s+4 by exact_mod_cast z) d
  linarith only [o,i,y₁,y₂,b]

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
