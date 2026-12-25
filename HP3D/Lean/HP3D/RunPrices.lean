module

public import HP3D.RunRates

/-! The three external generators and every individual long run. Linear prices are evaluated on finite histograms before passing to any limit. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

inductive Gen where
  | gap
  | plain
  | streak
  | run (m : ℕ)
  deriving DecidableEq, Repr

abbrev Price := Gen → ℝ

def Gen.Valid : Gen → Prop
  | .run m => 3 ≤ m
  | _ => True

def selected (f : Price) (m : ℕ) : ℝ := if 3 ≤ m then f (.run m) else 0

def total (l : List ℕ) (f : Price) := (l.map (selected f)).sum

def cost (L : Limit) (t : Sample) (f : Price) :=
  L.stats.G * f .gap + (L.stats.R-L.stats.F)*f .plain + L.stats.F*f .streak +
    total (list t) f / t.len

variable {f g : Price} {a b : ℝ} {L : Limit}

def Pays (L : Limit) (f : Price) (v : ℝ) :=
  Tendsto (fun t => cost L t f) L.net (𝓝 v)

namespace Pays

theorem add (hf : Pays L f a) (hg : Pays L g b) : Pays L (f+g) (a+b) := by
  apply (Tendsto.add hf hg).congr'
  apply Eventually.of_forall
  intro t
  have h : total (list t) (f+g) = total (list t) f + total (list t) g := by
    unfold total
    induction list t with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold selected
      split <;> simp [add_assoc,add_left_comm]
  simp only [cost,h,Pi.add_apply,add_div]
  ring

theorem scale (c : ℝ) (hf : Pays L f a) : Pays L (c • f) (c*a) := by
  apply (Tendsto.const_mul c hf).congr'
  apply Eventually.of_forall
  intro t
  have h : total (list t) (c • f) = c * total (list t) f := by
    unfold total
    induction list t with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold selected
      split <;> simp [mul_add]
  simp only [cost,h,Pi.smul_apply,smul_eq_mul]
  ring

theorem sub (hf : Pays L f a) (hg : Pays L g b) : Pays L (f-g) (a-b) := by
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem zero (L : Limit) : Pays L 0 0 := by
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  apply Eventually.of_forall
  intro t
  have h : selected 0 = fun _ => 0 := by funext m; simp [selected]
  simp [cost,total,h]

theorem nonneg (hf : Pays L f a) (h : ∀ i : Gen, i.Valid → 0 ≤ f i) : 0 ≤ a := by
  apply ge_of_tendsto hf
  apply Eventually.of_forall
  intro t
  have w : 0 ≤ L.stats.F := by
    simp only [Limit.stats]
    exact History.nonneg L History.streak
  have r : 0 ≤ L.stats.R - L.stats.F := by
    simp only [Limit.stats] at w ⊢
    linarith only [History.first L,History.second L,w]
  unfold cost
  apply add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (show 0 ≤ L.stats.G from (L.rate_bounds positive).1) (h .gap trivial))
    (mul_nonneg r (h .plain trivial)))
    (mul_nonneg w (h .streak trivial)))
  apply div_nonneg _ t.len_pos.le
  apply List.sum_nonneg
  intro x hx
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
  unfold selected
  split
  · exact h (.run m) (by assumption)
  exact le_rfl

theorem compare (hf : Pays L f a) (hg : Pays L g b)
    (h : ∀ i : Gen, i.Valid → f i ≤ g i) : a ≤ b :=
  sub_nonneg.mp ((hg.sub hf).nonneg fun i hi => sub_nonneg.mpr (h i hi))

theorem same (hf : Pays L f a) (hg : Pays L f b) : a = b := tendsto_nhds_unique hf hg

end Pays

end
end HP3D.Profile.Runs
