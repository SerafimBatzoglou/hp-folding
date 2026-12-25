module

public import HP3D.ReturnTrials

/-! Order preservation, constant shifts and bounds for the sequential means. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section
namespace Rates

variable (r : Rates) {p q : ℕ → ℝ} {u v : Side → ℝ} {m i : ℕ} {c : ℝ}

theorem more_le (a : ∀ j ≥ i, p j ≤ q j) (m : ℕ) : r.more p m i ≤ r.more q m i := by
  induction m generalizing i with
  | zero => exact a _ le_rfl
  | succ m ih =>
    simp only [more]
    exact add_le_add (mul_le_mul_of_nonneg_left (a _ le_rfl) (sub_nonneg.mpr (r.unit i).2))
      (mul_le_mul_of_nonneg_left (ih fun j h => a j (by omega)) (r.unit i).1)

theorem more_shift (c : ℝ) (p : ℕ → ℝ) (m i : ℕ) :
    r.more (fun j => p j+c) m i = r.more p m i + c := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [more,ih]
    ring

theorem more_const (c : ℝ) (m i : ℕ) : r.more (fun _ => c) m i = c := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [more,ih]
    ring

theorem lower (a : ∀ j ≥ i, c ≤ p j) (m : ℕ) : c ≤ r.more p m i :=
  (r.more_const c m i).ge.trans (r.more_le (p:=fun _ => c) a _)

theorem upper (a : ∀ j ≥ i, p j ≤ c) (m : ℕ) : r.more p m i ≤ c :=
  (r.more_le (q:=fun _ => c) a m).trans (r.more_const c m i).le

theorem test_le (a : ∀ j, u j ≤ v j) (m : ℕ) : r.test m u ≤ r.test m v := by
  unfold test
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (a _) (sub_nonneg.mpr (r.unit 0).2))
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr r.near.2)))
    (mul_le_mul_of_nonneg_left ?_ r.near.1)
  · exact r.more_le (fun i _ => a (i,false)) _
  exact r.more_le (fun i _ => a (i,true)) _

theorem test_shift (c : ℝ) (u : Side → ℝ) (m : ℕ) :
    r.test m (fun j => u j+c) = r.test m u + c := by
  unfold test
  rw [more_shift r c (fun i => u (i,false)),more_shift r c (fun i => u (i,true))]
  ring

theorem test_const (c : ℝ) (m : ℕ) : r.test m (fun _ => c) = c := by
  simp only [test,more_const]
  ring

theorem test_bounds (a : ∀ i, u i ∈ Set.Icc (0:ℝ) c) (m : ℕ) :
    r.test m u ∈ Set.Icc (0:ℝ) c := by
  exact ⟨(r.test_const 0 m).ge.trans
    (r.test_le (u:=fun _ => 0) (fun i => (a i).1) m),
    (r.test_le (v:=fun _ => c) (fun i => (a i).2) m).trans (r.test_const c m).le⟩

end Rates
end

end HP3D.Profile.Runs.Returns
