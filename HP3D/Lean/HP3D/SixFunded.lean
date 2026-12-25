module

public import HP3D.SixSurface

/-! One assignment covers the two return prices and the full transverse tangent together. Preparation and size bounds are uniform over all choices of rows. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

open FaceRows
variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : Finset ι} {next : ι → ι}
  {t : Sample} {s r w : ℕ} [NeZero s] {F : FaceRows ι t}
  {W y z : ℤ} {δ : ℝ} {ρ : Bool → ℝ}

def result (F : FaceRows ι t) (I : Finset ι) (next : ι → ι)
    (u v r w s : ℕ) (W y z : ℤ) (δ : ℝ) :=
  ∃ (a : ι → Fin s) (cash : ι → ℕ), F.Walks a cash ∧
    totalDue F u v r w s W y z δ ≤ credit F I next W a + (∑ i, (cash i:ℝ)) +
      5*deficit F I s W + extra u v δ*size F

theorem funded (rect : F.Rectangle W y z) (p : ∀ i, Prepared (F.panel i))
    (long : ∀ i, t.span ≤ (F.panel i).len) (g : ∀ f, Accurate t f (ρ f) δ)
    (big : 2*t.span+4 ≤ s) (precise : 9 ≤ δ*s)
    (e : ∀ i ∈ I, F.level (next i)=F.level i+1) (prices : BoardBound t r w δ) (u v : ℕ) :
    result F I next u v r w s W y z δ := by
  have q := total_bound (s:=s) rect p long g (by omega) precise e u v
  obtain ⟨a,k,h,b⟩ := pay (s:=s) p rect (by omega) (g false).tol.le prices u v
    (credit F I next W)
  exact ⟨a,k,h,by linarith only [b,q]⟩

theorem regularity {L : Limit} {lo hi : ℕ} (a : Covers L lo hi) (m : (lo,r,w) ∈ menu)
    (d : 0 < δ) :
    ∀ᶠ t in L.net, BoardBound t r w δ ∧ (∃ ρ : Bool → ℝ, ∀ f, Accurate t f (ρ f) δ) ∧
      (∀ i n, i+n ≤ t.len → ∀ rev, Parse.Dense t.span (orient rev (t.partWord i n))) ∧
      (∀ i n, i+n ≤ t.len → t.span ≤ n → n ≤ 50*Columns.span (t.partWord i n)) ∧
      9 ≤ δ*t.span := by
  have p := boards a m d
  obtain ⟨χ,C,h,_,_⟩ := a
  choose ρ g using fun f => stable h f
  have u := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp L.grows
  filter_upwards [p,
    eventually_all.mpr (fun f => (g f).2.2 _ d),Parse.dense h,h.window,
    tendsto_atTop.mp u (9/δ)] with t b x y z v
  refine ⟨b,⟨ρ,fun f => ⟨(g f).1,(g f).2.1,d,x f⟩⟩,y,z,?_⟩
  rw [mul_comm,← div_le_iff₀ d]
  exact le_trans v (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ t.mpos))

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
