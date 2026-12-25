module

public import HP3D.WallScore

/-! Pass the repaired sheet to the common limit. -/
@[expose] public section
namespace HP3D.Profile
open Filter Topology Lower

namespace Sample

def width (t : Sample) := t.n * t.n * t.m

theorem width_ge (t : Sample) : t.n ≤ t.width :=
  (Nat.le_mul_of_pos_right _ t.pos).trans
    (Nat.le_mul_of_pos_right _ (t.pos.trans_le t.big))

theorem shape (t : Sample) : t.len = 2*t.width*t.n := by
  unfold len arity width
  ring

theorem wide (t : Sample) (h : 4 ≤ t.n) :
    7 + 2*t.overall Profile.positive ≤
      2*t.score + 18*t.overall missed + 36*(1/(t.n:ℝ)) := by
  have ok : Series t.block (Scan.word t.a (Scan.left t.a) >>> t.s) := series t.fits
  have g := ok.score (t.pos.trans_le t.width_ge) t.pos (t.length.trans t.shape)
  have f : Menu.ones (Scan.word t.a (Scan.left t.a) >>> t.s) t.len =
      count missed t.a t.s t.len := shifted t.fits
  have p : count Profile.positive t.a t.s t.len = positives t.block :=
    (slice_counts t.fits).1
  rw [t.length,f,← p] at g
  have u : 7*t.len + 2*count Profile.positive t.a t.s t.len ≤
      2*value t.n t.block + 18*count missed t.a t.s t.len + 72*t.width := by
    have := monotone t.block h
    have := t.width_ge
    omega
  have e : 36*(1/(t.n:ℝ)) = 72*t.width/(t.len:ℝ) := by
    rw [← mul_div_assoc,mul_one,div_eq_div_iff (by exact_mod_cast t.pos.ne' : (t.n:ℝ) ≠ 0) t.len_pos.ne',t.shape]
    push_cast
    ring
  rw [e]
  simp only [score,overall,mean,← mul_div_assoc,← add_div]
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ t.len_pos,le_sub_iff_add_le]
  exact_mod_cast u

end Sample

theorem Limit.wide (L : Limit) :
    7 + 2*L.rate positive ≤ 2*L.Q + 18*L.rate missed := by
  have h := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 2).const_add 7)
    (((L.score_tends.const_mul 2).add ((L.tends missed).const_mul 18)).add
      (L.small_error.const_mul 36)) ((tendsto_atTop.mp L.grows 4).mono fun t e =>
        t.wide e)
  simpa using h

theorem Limit.misses_needed (L : Limit) :
    322820*L.rate positive + 130140*L.rate start + 133920*L.rate matched ≤
      58761 + 1981440*L.rate missed := by
  linarith only [L.signed,L.wide,L.split_long]

end HP3D.Profile
