module

public import HP3D.LimitingScore

/-! Linear rules for limiting prices, including the cancellation of
an arbitrary bounded change of potential on the original word. -/
@[expose] public section
namespace HP3D.Profile
open Filter Topology Finset

abbrev Observable := Gaps → ℕ → ℝ
noncomputable def average (f : Observable) (t : Sample) :=
  (∑ i ∈ range t.len, f t.a (t.s+i)) / t.len

def Avg (L : Limit) (f : Observable) (v : ℝ) :=
  Tendsto (average f) L.net (𝓝 v)

def indicator (f : Test) : Observable := fun a i => if f a i then 1 else 0

namespace Avg
variable {L : Limit} {f g : Observable} {v w : ℝ}

theorem test (L : Limit) (p : Test) : Avg L (indicator p) (L.rate p) := by
  apply (L.tends p).congr'
  apply Eventually.of_forall
  intro t
  simp [Sample.overall,mean,count,average,indicator]

theorem const (L : Limit) (c : ℝ) : Avg L (fun _ _ => c) c := by
  apply (tendsto_const_nhds (x:=c)).congr'
  apply Eventually.of_forall
  intro t
  simp [average,mul_div_cancel_left₀ _ (ne_of_gt t.len_pos)]

theorem unique (a : Avg L f v) (b : Avg L f w) : v = w := tendsto_nhds_unique a b

theorem congr (a : Avg L f v) (h : ∀ u i, f u i = g u i) : Avg L g v :=
  funext (fun u => funext (h u)) ▸ a

theorem le (a : Avg L f v) (b : Avg L g w)
    (h : ∀ u i, i < u.length → f u i ≤ g u i) : v ≤ w := by
  apply le_of_tendsto_of_tendsto a b
  apply Eventually.of_forall
  intro t
  apply div_le_div_of_nonneg_right _ t.len_pos.le
  apply sum_le_sum
  intro i hi
  have ht : t.s + t.len ≤ t.a.length := t.fits
  rw [mem_range] at hi
  exact h t.a _ (by omega)

theorem add (a : Avg L f v) (b : Avg L g w) :
    Avg L (fun u i => f u i + g u i) (v+w) := by
  apply (Tendsto.add a b).congr'
  exact Eventually.of_forall fun _ => by simp [average,sum_add_distrib,add_div]

theorem sub (a : Avg L f v) (b : Avg L g w) :
    Avg L (fun u i => f u i - g u i) (v-w) := by
  apply (Tendsto.sub a b).congr'
  exact Eventually.of_forall fun _ => by simp [average,sum_sub_distrib,sub_div]

theorem mul (a : Avg L f v) (c : ℝ) :
    Avg L (fun u i => c*f u i) (c*v) := by
  apply (Tendsto.const_mul c a).congr'
  exact Eventually.of_forall fun _ => by simp [average,← Finset.mul_sum,mul_div_assoc]

theorem sum {ι : Type} {F : ι → Observable} {V : ι → ℝ} (s : Finset ι)
    (h : ∀ j ∈ s, Avg L (F j) (V j)) :
    Avg L (fun u i => ∑ j ∈ s, F j u i) (∑ j ∈ s, V j) := by
  apply (tendsto_finsetSum (f:=fun j => average (F j)) s h).congr'
  refine Eventually.of_forall fun t => ?_
  simp only [average,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem cancel (L : Limit) (f : Observable) (C : ℝ) (h : ∀ u i, |f u i| ≤ C) :
    Avg L (fun u i => f u (i+1) - f u i) 0 := by
  have bd : Tendsto (fun t => (C+C) * (1/(t.len:ℝ))) L.net (𝓝 0) := by
    simpa using L.ends.const_mul (C+C)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [bd.eventually (gt_mem_nhds he)] with t ht
  have eq : (∑ i ∈ range t.len, (f t.a (t.s+i+1) - f t.a (t.s+i))) =
      f t.a (t.s+t.len) - f t.a t.s := by
    simpa [add_assoc] using sum_range_sub (fun i => f t.a (t.s+i)) t.len
  rw [Real.dist_eq,sub_zero,average,eq,abs_div,abs_of_pos t.len_pos]
  rw [← mul_div_assoc,mul_one] at ht
  apply lt_of_le_of_lt _ ht
  apply div_le_div_of_nonneg_right _ t.len_pos.le
  exact le_trans (abs_sub _ _) (add_le_add (h _ _) (h _ _))

theorem succ (a : Avg L f v) (C : ℝ) (h : ∀ u i, |f u i| ≤ C) :
    Avg L (fun u i => f u (i+1)) v := by
  have g := (cancel L f C h).add a
  simp only [zero_add,sub_add_cancel] at g
  exact g

theorem shift (a : Avg L f v) (C : ℝ) (h : ∀ u i, |f u i| ≤ C) (k : ℕ) :
    Avg L (fun u i => f u (i+k)) v := by
  induction k with
  | zero => exact a
  | succ k ih =>
    apply (ih.succ C (fun u i => h u (i+k))).congr
    intro u i
    rw [show i+1+k = i+(k+1) by omega]

end Avg

theorem Limit.shift (L : Limit) (f : Test) (k : ℕ) :
    L.rate (fun a i => f a (i+k)) = L.rate f := by
  apply (Avg.test _ _).unique
  exact (Avg.test L f).shift 1 (by intro a i; simp [indicator]; split <;> norm_num) k

end HP3D.Profile
