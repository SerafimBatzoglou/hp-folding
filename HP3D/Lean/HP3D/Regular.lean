module

public import HP3D.Interior

/-! Uniform estimates with a fixed allowance per cut. The cost of a cut is measured in aligned sample pieces. -/
@[expose] public section
namespace HP3D.Profile
open Finset Filter Topology
open scoped Classical
noncomputable section

def Regular (L : Limit) (u : Gaps → ℝ) (v : ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ t in L.net, ∀ b n : ℕ, b+n ≤ t.len →
    |u (t.partWord b n) - n*v| ≤ K*t.m + δ*n

namespace Regular

variable {L : Limit} {u w : Gaps → ℝ} {v z : ℝ}

theorem of_count (L : Limit) (f : Test) (p : Gaps → ℕ) (c : ℕ)
    (a : ∀ (a : Gaps) (s n : ℕ), s+n ≤ a.length →
      p (segment a s n) ≤ count f a s n + c ∧ count f a s n ≤ p (segment a s n) + c) :
    Regular L (fun a => p a) (L.rate f) := by
  refine ⟨2+c,by positivity,?_⟩
  intro δ h
  filter_upwards [L.interior f h] with t g
  intro b n e
  have d := a t.a (t.s+b) n (t.fits_part e)
  have d₁ : (p (t.partWord b n):ℝ) ≤ count f t.a (t.s+b) n + (c:ℝ) := by
    exact_mod_cast d.1
  have d₂ : (count f t.a (t.s+b) n:ℝ) ≤ p (t.partWord b n) + (c:ℝ) := by
    exact_mod_cast d.2
  have j := abs_le.mp (g _ _ e)
  have k := le_mul_of_one_le_right (show (0:ℝ) ≤ c by positivity)
    (show (1:ℝ) ≤ t.m by exact_mod_cast t.mpos)
  rw [abs_le]
  constructor <;> linarith only [d₁,d₂,j.1,j.2,k]

theorem length (L : Limit) : Regular L (fun a => a.length) 1 := by
  refine ⟨0,le_rfl,fun δ h => Eventually.of_forall fun t b n e => ?_⟩
  simp only [t.size_part e,mul_one,sub_self,abs_zero,zero_mul,zero_add]
  positivity

theorem zero (L : Limit) : Regular L (fun _ => 0) 0 := by
  refine ⟨0,le_rfl,fun δ h => Eventually.of_forall fun t b n _ => ?_⟩
  simp only [mul_zero,sub_self,abs_zero,zero_mul,zero_add]
  positivity

theorem add (a : Regular L u v) (d : Regular L w z) :
    Regular L (fun x => u x + w x) (v+z) := by
  obtain ⟨A,ap,a⟩ := a
  obtain ⟨B,bp,d⟩ := d
  refine ⟨A+B,by positivity,?_⟩
  intro δ h
  filter_upwards [a _ (half_pos h),d _ (half_pos h)] with t x y
  intro b n e
  have g := abs_le.mp (x b n e)
  have k := abs_le.mp (y b n e)
  rw [abs_le]
  constructor <;> linarith only [g.1,g.2,k.1,k.2]

theorem mul (a : Regular L u v) (c : ℝ) : Regular L (fun x => c*u x) (c*v) := by
  by_cases z : c = 0
  · simpa [z] using zero L
  obtain ⟨A,ap,a⟩ := a
  have p := abs_pos.mpr z
  refine ⟨|c| * A,by positivity,?_⟩
  intro δ h
  filter_upwards [a _ (div_pos h p)] with t x
  intro b n e
  rw [mul_left_comm (n:ℝ) c,← mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_left (x b n e) p.le).trans
  rw [mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ p.ne']

theorem sub (a : Regular L u v) (d : Regular L w z) :
    Regular L (fun x => u x - w x) (v-z) := by
  simpa [sub_eq_add_neg] using a.add (d.mul (-1))

theorem sum {ι : Type} (s : Finset ι) {p : ι → Gaps → ℝ} {f : ι → ℝ}
    (a : ∀ i ∈ s, Regular L (p i) (f i)) :
    Regular L (fun x => ∑ i ∈ s, p i x) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero L
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (a _ (mem_insert_self ..)).add (ih fun j hj => a j (mem_insert_of_mem hj))

end Regular

end
end HP3D.Profile
