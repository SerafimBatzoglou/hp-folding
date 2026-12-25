module

public import HP3D.StripWindow

/-! Signed linear combinations of five-flag counts, with an arbitrary common denominator. One ceiling on the whole word avoids any per-row rounding loss. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Affine

abbrev Terms := List (ℤ × Five)

def total : Terms → Flags → ℤ
  | [], _ => 0
  | (c,p)::l, f => c * hits p f + total l f

noncomputable def result (L : Limit) : Terms → ℝ
  | [] => 0
  | (c,p)::l => c * L.rate (atGap p) + result L l

theorem marginal (L : Limit) (l : Terms) :
    Tendsto (fun t => (total l (flags t.block):ℝ)/t.len) L.net (𝓝 (result L l)) := by
  induction l with
  | nil => simp [total,result]
  | cons x l ih =>
    obtain ⟨c,p⟩ := x
    simpa only [density,total,result,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,
      mul_div_assoc] using ((converges L p).const_mul (c:ℝ)).add ih

structure Invoice where
  d : ℕ
  base : ℤ
  parts : Terms

namespace Invoice

def raw (q : Invoice) (f : Flags) := q.base*f.length + total q.parts f
def ask (q : Invoice) (f : Flags) : ℤ :=
  200*(f.length:ℤ) - 200*f.count true - (-200*q.raw f / q.d)

noncomputable def price (q : Invoice) (L : Limit) := (q.base + result L q.parts) / (q.d:ℝ)

variable {q : Invoice}

theorem finite {D K N v : ℕ} (d : 0 < q.d) (w : Gaps) (e : D ≤ N)
    (o : Offered D (flags w) v) (r : q.ask (flags w) ≤ 100*(v:ℤ)+K) :
    (q.raw (flags w):ℝ) / q.d ≤ HP3D.value N w + (2226 + 212*(D:ℝ) + K) := by
  rw [ask,flags_count,show (flags w).length=w.length by simp [flags]] at r
  have u := o.bound e
  have t : -(-200 * q.raw (flags w) / (q.d:ℤ)) ≤
      200 * ((HP3D.value N w:ℤ) + (2226+212*(D:ℤ)+K)) := by omega
  have a := Int.ediv_mul_le (-200 * q.raw (flags w)) (by omega : (q.d:ℤ)≠0)
  have b := mul_le_mul_of_nonneg_right t (by omega : (0:ℤ)≤q.d)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<q.d)).mpr
  have g : q.raw (flags w) ≤
      ((HP3D.value N w:ℤ) + (2226+212*(D:ℤ)+K)) * q.d := by linarith only [a,b]
  exact_mod_cast g

theorem limit (q : Invoice) (L : Limit) :
    Tendsto (fun t => (q.raw (flags t.block):ℝ) / q.d / t.len) L.net (𝓝 (q.price L)) := by
  apply (((marginal L q.parts).const_add (q.base:ℝ)).div_const (q.d:ℝ)).congr
  intro t
  rw [raw,show (flags t.block).length=t.len by simp [flags]]
  push_cast
  rw [div_right_comm _ (q.d:ℝ),add_div _ _ (t.len:ℝ),mul_div_cancel_right₀ _ t.len_pos.ne']

theorem physical (d : 0 < q.d) (h : Train.Pays q.ask) (L : Limit) : q.price L ≤ L.Q := by
  obtain ⟨D,K,a⟩ := h
  let C : ℝ := 2226+212*(D:ℝ)+K
  have u := L.score_tends.add (L.ends.const_mul C)
  rw [mul_zero,add_zero] at u
  refine le_of_tendsto_of_tendsto (q.limit L) u ?_
  filter_upwards [tendsto_atTop.mp L.grows D] with t b
  obtain ⟨v,x,r⟩ := a (flags t.block)
  change (q.raw (flags t.block):ℝ) / q.d / t.len ≤
    (HP3D.value t.n t.block:ℝ)/t.len + C*(1/t.len)
  rw [← mul_div_assoc,mul_one,← add_div]
  exact div_le_div_of_nonneg_right (finite d _ b x r) t.len_pos.le

end Invoice
end Detour.Library.Affine

end HP3D.Profile.Runs.Strip
