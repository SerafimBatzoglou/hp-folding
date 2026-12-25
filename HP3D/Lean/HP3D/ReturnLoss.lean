module

public import HP3D.ReturnBounds

/-! One-sided error control. Each tested row costs at most the rate shortfall times the range of possible payments. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section
namespace Rates

def Close (r s : Rates) (m : ℕ) (δ : ℝ) :=
  (∀ i ≤ m, r.pair i ≤ s.pair i + δ) ∧ r.triple ≤ s.triple + δ

variable {r s : Rates} {m i : ℕ} {δ B : ℝ}

theorem more_loss (e : 0 ≤ δ) (b : 0 ≤ B)
    (a : ∀ j, i ≤ j → j < i+m → r.pair j ≤ s.pair j + δ)
    {p : ℕ → ℝ} (mono : Monotone p) (bd : ∀ j, p j ∈ Set.Icc (0:ℝ) B) :
    r.more p m i ≤ s.more p m i + m*δ*B := by
  induction m generalizing i with
  | zero => simp [more]
  | succ m ih =>
    have t := ih (i:=i+1) (fun j u v => a j (by omega) (by omega))
    have l := r.lower (p:=p) (i:=i+1) (c:=p i) (fun j h => mono (by omega)) m
    have h := r.upper (p:=p) (i:=i+1) (fun j _ => (bd j).2) m
    have c := mul_le_mul_of_nonneg_right (a i le_rfl (by omega)) (sub_nonneg.mpr l)
    have d := mul_le_mul_of_nonneg_left t (s.unit i).1
    have f := mul_le_mul_of_nonneg_left
      (show r.more p m (i+1)-p i ≤ B by linarith only [h,(bd i).1]) e
    have g := mul_le_mul_of_nonneg_right (s.unit i).2
      (show 0 ≤ (m:ℝ)*δ*B by positivity)
    simp only [more,Nat.cast_add,Nat.cast_one]
    linarith only [c,d,f,g]

theorem test_loss (e : 0 ≤ δ) (b : 0 ≤ B) (a : r.Close s m δ)
    {p : Side → ℝ} (mono : Monotone p) (bd : ∀ j, p j ∈ Set.Icc (0:ℝ) B) :
    r.test m p ≤ s.test m p + (m+1:ℝ)*δ*B := by
  let x := p (0,false)
  let y := fun u : Bool => r.more (fun i => p (i,u)) m 1
  let z := fun u : Bool => s.more (fun i => p (i,u)) m 1
  have l : x ≤ y false := r.lower (p:=fun i => p (i,false)) (c:=p (0,false)) (fun j _ => mono ⟨Nat.zero_le j,le_rfl⟩) m
  have t : y false ≤ y true := r.more_le
    (p:=fun i => p (i,false)) (q:=fun i => p (i,true)) (fun _ _ => mono ⟨le_rfl,show false ≤ true by decide⟩) m
  have h : y true ≤ B := r.upper (fun j _ => (bd (j,true)).2) m
  have w (u : Bool) : y u ≤ z u + m*δ*B := by
    apply more_loss e b (fun j _ hj => a.1 j (by omega))
    · exact fun _ _ ht => mono ⟨ht,le_rfl⟩
    exact fun j => bd (j,u)
  have u := mul_le_mul_of_nonneg_right (a.1 0 (Nat.zero_le _)) (sub_nonneg.mpr l)
  have v := mul_le_mul_of_nonneg_right a.2 (sub_nonneg.mpr t)
  have d := mul_le_mul_of_nonneg_left (w false) (sub_nonneg.mpr s.near.2)
  have f := mul_le_mul_of_nonneg_left (w true) s.near.1
  have g := mul_le_mul_of_nonneg_right (s.unit 0).2
    (show 0 ≤ (m:ℝ)*δ*B by positivity)
  have j := mul_le_mul_of_nonneg_left
    (show y true - x ≤ B by have hx : 0 ≤ x := (bd _).1; linarith only [h,hx]) e
  change (1-r.pair 0)*x + (r.pair 0-r.triple)*y false + r.triple*y true ≤
    (1-s.pair 0)*x + (s.pair 0-s.triple)*z false + s.triple*z true + _
  linarith only [u,v,d,f,g,j]

theorem reward_loss {r' s' : Rates} (e : 0 ≤ δ) (b : 0 ≤ B)
    (a : r.Close s 7 δ) (a' : r'.Close s' 5 δ)
    {p : Side → Side → ℝ} (mx : ∀ j, Monotone fun i => p i j)
    (my : ∀ i, Monotone (p i)) (bd : ∀ i j, p i j ∈ Set.Icc (0:ℝ) B) :
    r.reward r' p ≤ s.reward s' p + 14*δ*B := by
  have t := test_loss e b a (p:=fun i => r'.test 5 (p i))
    (fun _ _ h => r'.test_le (fun j => mx j h) _)
    (fun i => r'.test_bounds (bd i) 5)
  have u := s.test_le (u:=fun i => r'.test 5 (p i))
    (v:=fun i => s'.test 5 (p i) + ((5:ℕ)+1:ℝ)*δ*B)
    (fun i => test_loss e b a' (my i) (bd i)) 7
  rw [test_shift s _ (fun i => s'.test 5 (p i))] at u
  unfold reward
  push_cast at t u
  linarith only [t,u]

end Rates
end

end HP3D.Profile.Runs.Returns
