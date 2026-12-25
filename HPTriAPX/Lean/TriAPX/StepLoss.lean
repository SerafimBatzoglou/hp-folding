module
public import TriAPX.Sample
public import Mathlib.Algebra.BigOperators.Intervals

/-! Twice the projection loss of any selected steps on a side.
For an entire interval this is a statement about its endpoints. -/
@[expose] public section
namespace TriAPX.Stops
open Finset Projection
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

def stepLoss (i : Ray) (n : ℕ) : ℤ :=
  2 - proj (normal (W.alongDir i)) (W.sample i (n+1)-W.sample i n)

def loss (i : Ray) (T : Finset ℕ) := ∑ n ∈ T, W.stepLoss i n

theorem step_nonneg (i : Ray) (n : ℕ) : 0 ≤ W.stepLoss i n := by
  have := gauge_dir (W.sample_step i n)
  have := (normal_bound (W.alongDir i) (W.sample i (n+1)-W.sample i n)).2
  unfold stepLoss
  omega

theorem loss_mono (i : Ray) {T U : Finset ℕ} (le : T ⊆ U) : W.loss i T ≤ W.loss i U :=
  sum_le_sum_of_subset_of_nonneg le (fun n _ _ => W.step_nonneg i n)

theorem interval_loss (i : Ray) {a b : ℕ} (le : a ≤ b) :
    W.loss i (Ico a b) =
      2*((b : ℤ)-a)-proj (normal (W.alongDir i)) (W.sample i b-W.sample i a) := by
  let f (n : ℕ) := 2*(n : ℤ) - proj (normal (W.alongDir i)) (W.sample i n)
  have eq (n) : W.stepLoss i n = f (n+1)-f n := by
    simp only [stepLoss,proj_sub,f,Int.natCast_succ]
    omega
  simp only [loss,eq,sum_Ico_sub f le,proj_sub]
  unfold f
  omega

theorem interval_gauge (i : Ray) {a b : ℕ} (le : a ≤ b) :
    2*((b : ℤ)-a-gauge (W.sample i b-W.sample i a)) ≤ W.loss i (Ico a b) := by
  rw [W.interval_loss i le]
  have := (normal_bound (W.alongDir i) (W.sample i b-W.sample i a)).2
  omega

theorem connector (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (i : Ray) {b : ℕ} (end_le : b ≤ W.duration i) (a : ℕ) :
    proj (W.common i) (W.sample (i+1) a - W.sample i b) ≤ W.gap i-b+a := by
  apply (axes_bound (W.local_table s per i).1 _).trans
  have l := W.sample_dist i end_le
  rw [W.sample_end,W.duration_eq] at l
  have r := W.sample_dist (i+1) (Nat.zero_le a)
  have := gauge_triangle (W.sample (i+1) a) (W.sample (i+1) 0) (W.sample i b)
  omega

theorem account (a b : Ray → ℕ) :
    ∑ i, (((b i : ℤ)-a i) + (W.gap i-b i+a (i+1))) = (C.len : ℤ) := by
  have inj : Function.Injective (fun i : Ray => i+1) := by
    have t : ∀ i j : Ray, i+1 = j+1 → i = j := by decide +kernel
    exact fun _ _ => t _ _
  have shift : (∑ i : Ray, (a (i+1) : ℤ)) = ∑ i : Ray, (a i : ℤ) :=
    (Equiv.ofBijective _ inj.bijective_of_finite).sum_comp (fun i => (a i : ℤ))
  simp only [sum_add_distrib,sum_sub_distrib,W.sum,shift]
  omega

theorem bracketed (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (a b : Ray → ℕ) (ab : ∀ i, a i ≤ b i) (bt : ∀ i, b i ≤ W.duration i)
    (T : Ray → Finset ℕ) (sub : ∀ i, T i ⊆ Ico (a i) (b i)) :
    ∑ i, W.loss i (T i) ≤ 2*((C.len : ℤ)-C.box.total) +
      ∑ i, (W.depth i (W.sample i (a i)) + W.depth i (W.sample i (b i))) := by
  have bound := budget W.common (fun i => W.sample i (a i)) (fun i => W.sample i (b i))
    (fun i => (b i : ℤ)-a i) (fun i => W.gap i-b i+a (i+1)) W.support
    (fun i => W.loss i (T i))
    (fun i => by
      rw [W.doubled s per,←W.interval_loss i (ab i)]
      exact W.loss_mono i (sub i))
    (fun i => W.connector s per i (bt i) (a (i+1)))
  simpa only [W.account,W.support_sum s per,W.depth_eq s per] using bound

end TriAPX.Stops
