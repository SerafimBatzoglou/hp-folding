module
public import TriAPX.Central

/-! Every departure from the intended direction costs at least
one unit of doubled loss. Its entire displacement error is also
bounded by that loss. -/
@[expose] public section
namespace TriAPX
open Finset

theorem drift_unit : ∀ i : Ray, ∀ z ∈ dirs,
    gauge (z - vec i) ≤ 2-proj (normal i) z ∧
    (z ≠ vec i → 1 ≤ 2-proj (normal i) z) := by decide +kernel

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

def err (i : Ray) (n : ℕ) :=
  W.sample i n - scaleSite n (vec (W.alongDir i))

def wrong (i : Ray) (a b : ℕ) :=
  (Ico a b).filter fun n => W.sample i (n+1)-W.sample i n ≠ vec (W.alongDir i)

theorem drift_step (i : Ray) (n : ℕ) : gauge (W.err i (n+1)-W.err i n) ≤ W.stepLoss i n := by
  have e : W.err i (n+1)-W.err i n =
      (W.sample i (n+1)-W.sample i n)-vec (W.alongDir i) := by
    rw [err,err,Int.natCast_succ,scale_step]
    simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    omega
  rw [e]
  exact (drift_unit _ _ (W.sample_step i n)).1

theorem charged (i : Ray) (a b : ℕ) : ((W.wrong i a b).card : ℤ) ≤ W.loss i (Ico a b) := by
  have h : ∑ _ ∈ W.wrong i a b, (1 : ℤ) ≤ W.loss i (W.wrong i a b) := by
    apply sum_le_sum
    intro n hn
    exact (drift_unit _ _ (W.sample_step i n)).2 (mem_filter.mp hn).2
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (W.loss_mono i (filter_subset _ _))

theorem drift (i : Ray) {a b : ℕ} (le : a ≤ b) :
    gauge (W.err i b-W.err i a) ≤ W.loss i (Ico a b) := by
  induction le with
  | refl => simp [gauge,loss]
  | @step n h ih =>
    have eq : W.loss i (Ico a (n+1)) = W.loss i (Ico a n) + W.stepLoss i n := by
      rw [W.interval_loss i (le_trans h (Nat.le_succ n)),W.interval_loss i h]
      simp only [stepLoss,proj_sub,Nat.succ_eq_add_one,Int.natCast_succ]
      omega
    rw [Nat.succ_eq_add_one,eq]
    exact (gauge_triangle _ (W.err i n) _).trans
      (by rw [add_comm]; exact add_le_add ih (W.drift_step i n))

theorem relative (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (i : Ray) (a b : ℕ) :
    W.sample i b - (W.sample i a + scaleSite ((b : ℤ)-a) (W.side i)) =
      W.err i b - W.err i a := by
  rw [(W.local_table s per i).2.1]
  simp only [err,scaleSite,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  constructor <;> ring

end Stops
end TriAPX
