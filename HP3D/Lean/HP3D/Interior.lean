module

public import HP3D.ReturnCredit

/-! Arbitrary subsegments of a sample. Two partial pieces suffice, regardless of the length or offset of the subsegment. -/
@[expose] public section
namespace HP3D.Profile
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Sample

def partWord (t : Sample) (b l : ℕ) := segment t.a (t.s+b) l

theorem fits_part (t : Sample) {b l : ℕ} (e : b+l ≤ t.len) : t.s+b+l ≤ t.a.length := by
  have z : t.s+t.len ≤ t.a.length := t.fits
  omega

theorem size_part (t : Sample) {b l : ℕ} (e : b+l ≤ t.len) :
    (t.partWord b l).length = l := size (t.fits_part e)

theorem cut (t : Sample) {b l : ℕ} (e : b+l ≤ t.len) :
    segment t.block b l = t.partWord b l := by
  unfold segment block partWord
  simp only [segment,List.drop_take,List.drop_drop,List.take_take]
  rw [min_eq_left (by omega)]

theorem divided (t : Sample) {f : Test} (g : t.Good f) (b l : ℕ) (e : b+l ≤ t.len) :
    |(count f t.a (t.s+b) l:ℝ) - l*t.overall f| ≤ 2*t.m + l*(1/(t.n:ℝ)) := by
  let k := l / t.m
  let j := b / t.m
  let d := b % t.m
  let r := l % t.m
  have eb : j*t.m+d=b := Nat.div_add_mod' b t.m
  have el : k*t.m+r=l := Nat.div_add_mod' l t.m
  have hd : d < t.m := Nat.mod_lt _ t.mpos
  have hr : r < t.m := Nat.mod_lt _ t.mpos
  have a : j+k ≤ arity t.n := by
    apply le_of_mul_le_mul_right _ t.mpos
    rw [Nat.add_mul]
    unfold len at e
    omega
  have v := t.aligned g j k a
  rw [← Nat.cast_mul] at v
  have u := moved f t.a (t.s+j*t.m) (k*t.m) d
  rw [add_assoc,eb] at u
  have w : (count f t.a (t.s+b+k*t.m) r:ℝ) ≤ r := by exact_mod_cast count_max ..
  have w₀ : (0:ℝ) ≤ count f t.a (t.s+b+k*t.m) r := by positivity
  have x : t.overall f ∈ Set.Icc (0:ℝ) 1 := mean_bounds ..
  have y : (r:ℝ)*t.overall f ∈ Set.Icc (0:ℝ) r :=
    ⟨mul_nonneg (by positivity) x.1,mul_le_of_le_one_right (by positivity) x.2⟩
  have d' : (d:ℝ) ≤ t.m := by exact_mod_cast hd.le
  have r' : (r:ℝ) ≤ t.m := by exact_mod_cast hr.le
  have z : (0:ℝ) ≤ r*(1/(t.n:ℝ)) := by positivity
  rw [← el,count_add,Nat.cast_add,Nat.cast_add]
  rw [abs_le] at v u ⊢
  constructor <;> linarith only [v.1,v.2,u.1,u.2,w,w₀,y.1,y.2,d',r',z]

end Sample

theorem Limit.interior (L : Limit) (f : Test) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ t in L.net, ∀ b l, b+l ≤ t.len →
      |(count f t.a (t.s+b) l:ℝ) - l*L.rate f| ≤ 2*t.m + δ*l := by
  have u := L.small_error.add ((L.tends f).sub_const (L.rate f) |>.abs)
  rw [sub_self,abs_zero,add_zero] at u
  filter_upwards [L.small f,u.eventually (gt_mem_nhds h)] with t g v
  intro b l e
  change 1/(t.n:ℝ) + |t.overall f - L.rate f| < δ at v
  have w := mul_le_mul_of_nonneg_left v.le (show (0:ℝ) ≤ l by positivity)
  have x := abs_le.mp (t.divided g b l e)
  have y := abs_le.mp (le_refl |(l:ℝ)*(t.overall f - L.rate f)|)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg l)] at y
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2,w]

end
end HP3D.Profile
