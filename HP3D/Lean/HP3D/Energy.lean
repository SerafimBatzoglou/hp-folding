module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! A finite alternative to selecting an input-dependent dyadic scale.
The frequencies are measured on the original word before cutting. -/
@[expose] public section
namespace HP3D

/-- An admissible block at level n+1 has equally sized children at level n.
The surplus over the required contact price is measured per H in fixed
units. Joining must preserve the sum of child surpluses. -/
structure Scales (X I J : Type) [Fintype I] [Fintype J] where
  valid : ℕ → X → Prop
  child : ℕ → X → I → X
  freq : X → J → ℝ
  gain : X → ℝ
  closed : ∀ {n x}, valid (n+1) x → ∀ i, valid n (child n x i)
  bounds : ∀ {n x}, valid n x → ∀ j, 0 ≤ freq x j ∧ freq x j ≤ 1
  mean : ∀ {n x}, valid (n+1) x → ∀ j,
    ∑ i, freq (child n x i) j = Fintype.card I * freq x j
  join : ∀ {n x}, valid (n+1) x →
    ∑ i, gain (child n x i) ≤ Fintype.card I * gain x

namespace Scales
variable {X I J : Type} [Fintype I] [Fintype J] (s : Scales X I J)
  {n : ℕ} {x : X}

def energy (x : X) := ∑ j, (s.freq x j)^2

def variation (n : ℕ) (x : X) :=
  ∑ i, ∑ j, (s.freq (s.child n x i) j - s.freq x j)^2

theorem energy_nonneg (x : X) : 0 ≤ s.energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_le (h : s.valid n x) : s.energy x ≤ (Fintype.card J : ℝ) := by
  calc
    _ ≤ ∑ _ : J, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨a,b⟩ := s.bounds h j
      nlinarith
    _ = _ := by simp

theorem variance (h : s.valid (n+1) x) :
    s.variation n x = (∑ i, s.energy (s.child n x i)) -
      Fintype.card I * s.energy x := by
  unfold variation energy
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => (s.freq (s.child n x i) j)^2),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, s.mean h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The subtraction forces an uneven split to spend a definite amount
of the remaining margin. -/
def potential (x : X) := ((Fintype.card J : ℝ) + 1) * s.gain x - s.energy x

theorem split_le (h : s.valid (n+1) x) :
    (∑ i, s.potential (s.child n x i)) + s.variation n x ≤
    Fintype.card I * s.potential x := by
  rw [s.variance h]
  unfold potential
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have a := mul_le_mul_of_nonneg_left (s.join h)
    (show (0:ℝ) ≤ (Fintype.card J : ℝ) + 1 by positivity)
  linarith only [a]

def Uniform (ε : ℝ) (n : ℕ) (x : X) : Prop :=
  ∀ i j, |s.freq (s.child n x i) j - s.freq x j| < ε

theorem small_variation {ε : ℝ} (e : 0 < ε) (h : s.variation n x < ε^2) :
    s.Uniform ε n x := by
  intro i j
  have one : (s.freq (s.child n x i) j - s.freq x j)^2 ≤ s.variation n x := by
    apply le_trans (b := ∑ k, (s.freq (s.child n x i) k - s.freq x k)^2)
    · exact Finset.single_le_sum (f := fun k => (s.freq (s.child n x i) k - s.freq x k)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    · exact Finset.single_le_sum
        (f := fun l => ∑ k, (s.freq (s.child n x l) k - s.freq x k)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have t := lt_of_le_of_lt one h
  rw [abs_lt]
  constructor <;> nlinarith

variable [Nonempty I]

theorem descend {d ε : ℝ} (e : 0 < ε) (step : Fintype.card I * d < ε^2)
    (h : s.valid (n+1) x) (irregular : ¬ s.Uniform ε n x) :
    ∃ i, s.potential (s.child n x i) ≤ s.potential x - d := by
  have b := le_of_not_gt (mt (s.small_variation e) irregular)
  by_contra! no
  have big := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => no i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at big
  linarith only [s.split_le h,b,big,step]

/-- The assumed lower bound on uniform blocks is one unit of gain.
All constants, including the height, are independent of the input. -/
theorem finite_height {C d ε : ℝ} (e : 0 < ε) (step : Fintype.card I * d < ε^2)
    (bottom : ∀ x, s.valid 0 x → -C ≤ s.gain x)
    (good : ∀ n x, s.valid (n+1) x → s.Uniform ε n x → 1 ≤ s.gain x)
    (h : s.valid n x) (bad : s.potential x ≤ 0) (pos : 0 < d) :
    (n:ℝ) * d ≤ ((Fintype.card J : ℝ)+1) * C + Fintype.card J + s.potential x := by
  induction n generalizing x with
  | zero =>
    have l := mul_le_mul_of_nonneg_left (bottom x h)
      (show (0:ℝ) ≤ (Fintype.card J : ℝ) + 1 by positivity)
    unfold potential
    push_cast
    linarith only [l, s.energy_le h]
  | succ n ih =>
    have ir : ¬ s.Uniform ε n x := by
      intro u
      have a := mul_le_mul_of_nonneg_left (good n x h u)
        (show (0:ℝ) ≤ (Fintype.card J : ℝ) + 1 by positivity)
      unfold potential at bad
      linarith only [a, bad, s.energy_le h]
    obtain ⟨i,le⟩ := s.descend e step h ir
    have a := ih (s.closed h i) (by linarith only [le, bad, pos])
    push_cast
    linarith only [a, le]

theorem fixed_size {C ε : ℝ} (e : 0 < ε)
    (bottom : ∀ x, s.valid 0 x → -C ≤ s.gain x)
    (good : ∀ n x, s.valid (n+1) x → s.Uniform ε n x → 1 ≤ s.gain x) :
    ∃ N, ∀ n ≥ N, ∀ x, s.valid n x → 0 < s.gain x := by
  let d := ε^2 / ((Fintype.card I : ℝ) + 1)
  have dp : 0 < d := by unfold d; positivity
  have step : Fintype.card I * d < ε^2 := by
    have a : d * ((Fintype.card I : ℝ) + 1) = ε^2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [a,dp]
  obtain ⟨N,hN⟩ := exists_nat_gt ((((Fintype.card J : ℝ)+1) * C + Fintype.card J)/d)
  refine ⟨N,fun n hn y hy => ?_⟩
  by_contra! small
  have low : s.potential y ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) small).trans
      (s.energy_nonneg y))
  have top := (div_lt_iff₀ dp).mp (hN.trans_le (Nat.cast_le.mpr hn))
  linarith only [top, s.finite_height e step bottom good hy low dp, low]

end Scales
end HP3D
