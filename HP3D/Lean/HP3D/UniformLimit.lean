module

public import HP3D.Ambient
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The contrapositive of the uniform-block reduction. Any remaining
obstruction has a simultaneous limit for every fixed whole-word test.
Only a finite collection of tests is ever needed at one finite stage. -/
@[expose] public section
namespace HP3D.Profile
open Filter Topology

/-- n levels, two rows apiece. Nominal width n²m with offsets of
range nm and aligned pieces of length m. -/
def arity (n : ℕ) := 2*n*n*n

theorem arity_pos {n : ℕ} (h : 0 < n) : 0 < arity n := by unfold arity; positivity

structure Sample where
  a : Gaps
  s : ℕ
  n : ℕ
  m : ℕ
  pos : 0 < n
  big : n ≤ m
  fits : s + arity n * m ≤ a.length
  low : 10 * gain n (segment a s (arity n * m)) < ((arity n * m : ℕ) : ℤ)

namespace Sample

def len (t : Sample) := arity t.n * t.m
def block (t : Sample) := segment t.a t.s t.len

@[simp] theorem length (t : Sample) : t.block.length = t.len := size t.fits

theorem grows (t : Sample) : t.n ≤ t.len :=
  t.big.trans (Nat.le_mul_of_pos_left _ (arity_pos t.pos))

theorem positive (t : Sample) : 0 < t.len := t.pos.trans_le t.grows

noncomputable def overall (t : Sample) (f : Test) := mean f t.a t.s t.len
noncomputable def part (t : Sample) (f : Test) (i : ℕ) := mean f t.a (t.s+i*t.m) t.m

def Good (t : Sample) (f : Test) :=
  ∀ i < arity t.n, |t.part f i - t.overall f| < 1 / (t.n : ℝ)

end Sample

theorem sample_exists (h : ¬Homogeneous) (n : ℕ) (p : 0 < n) (T : Finset Test) :
    ∃ t : Sample, t.n = n ∧ ∀ f ∈ T, t.Good f := by
  classical
  by_contra none
  apply h
  apply criteria T n (arity n) n (1/(n:ℝ)) (arity_pos p) p (by positivity)
  intro a s m big fits close
  by_contra! low
  apply none
  refine ⟨⟨a,s,n,m,p,big,fits,low⟩,rfl,?_⟩
  intro f g i k
  exact close i k f g

structure Limit where
  stream : Ultrafilter Sample
  grows : Tendsto Sample.n stream.toFilter atTop
  small : ∀ f : Test, ∀ᶠ t in stream.toFilter, t.Good f

theorem obstruction (h : ¬Homogeneous) : Nonempty Limit := by
  classical
  let I := ℕ × Finset Test
  choose pick ok using fun i : I => sample_exists h (i.1+1) (Nat.succ_pos _) i.2
  let feed := Ultrafilter.of (atTop : Filter I)
  refine ⟨⟨feed.map pick,?_,?_⟩⟩
  · rw [tendsto_atTop]
    intro k
    apply eventually_map.mpr
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ((k,∅) : I)] with i hi
    rw [(ok i).1]
    exact le_trans hi.1 (Nat.le_succ _)
  intro f
  apply eventually_map.mpr
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ((0,{f}) : I)] with i hi
  exact (ok i).2 f (hi.2 (Finset.mem_singleton_self _))

theorem finish (h : Limit → False) : Homogeneous :=
  by_contra fun g => (obstruction g).elim h

theorem count_bound (f : Test) (a : Gaps) (s n : ℕ) : count f a s n ≤ n := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum (by intros; split <;> omega)
    _ = n := by simp

theorem mean_bound (f : Test) (a : Gaps) (s : ℕ) {n : ℕ} (hn : 0 < n) :
    mean f a s n ∈ Set.Icc (0:ℝ) 1 := by
  unfold mean
  exact ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < n)).mpr (by
    exact_mod_cast count_bound f a s n)⟩

namespace Limit

variable (L : Limit)

abbrev net := L.stream.toFilter

instance : L.net.NeBot := L.stream.neBot

theorem converge {u : Sample → ℝ} {a b : ℝ} (h : ∀ t, u t ∈ Set.Icc a b) :
    ∃ z ∈ Set.Icc a b, Tendsto u L.net (𝓝 z) := by
  apply (isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc) (L.stream.map u)
  rw [Ultrafilter.coe_map,le_principal_iff]
  change ∀ᶠ t in L.net, u t ∈ Set.Icc a b
  exact Eventually.of_forall h

theorem exists_rate (f : Test) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, Tendsto (fun t => t.overall f) L.net (𝓝 z) :=
  L.converge (fun t => mean_bound f t.a t.s t.positive)

noncomputable def rate (f : Test) := (L.exists_rate f).choose

theorem rate_bounds (f : Test) : 0 ≤ L.rate f ∧ L.rate f ≤ 1 :=
  (L.exists_rate f).choose_spec.1

theorem tends (f : Test) : Tendsto (fun t => t.overall f) L.net (𝓝 (L.rate f)) :=
  (L.exists_rate f).choose_spec.2

theorem large : Tendsto Sample.len L.net atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [tendsto_atTop.mp L.grows k] with t h using h.trans t.grows

theorem small_error : Tendsto (fun t => 1 / (t.n : ℝ)) L.net (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp L.grows

theorem precision (f : Test) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ t in L.net, ∀ i < arity t.n, |t.part f i - L.rate f| < δ := by
  have g := half_pos h
  filter_upwards [L.small f, (L.small_error.eventually (gt_mem_nhds g)),
    Metric.tendsto_nhds.mp (L.tends f) _ g] with t u e v
  intro i k
  rw [Real.dist_eq] at v
  have b := (u i k).trans e
  linarith [abs_sub_le (t.part f i) (t.overall f) (L.rate f)]

end Limit
end HP3D.Profile
