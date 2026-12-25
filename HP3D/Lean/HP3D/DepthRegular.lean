module

public import HP3D.DepthInvoice

/-! Uniform rates for bounded functions of run lengths and for functions with bounded discrepancy from a rational multiple of the run length. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def collect (f : ℕ → ℕ) (l : List ℕ) := (l.map f).sum

def HasRate (L : Limit) (f : ℕ → ℕ) :=
  ∃ v : ℝ, Regular L (fun a => collect f (sizes 1 a)) v

theorem bounded_rate (L : Limit) {f : ℕ → ℕ} {K : ℕ} (h : ∀ m, f m < K) :
    HasRate L f := by
  let test (i m : ℕ) := decide (f m=i)
  have v (l : List ℕ) : (collect f l:ℝ) =
      ∑ i ∈ range K, (i:ℝ)*l.countP (test i) := by
    induction l with
    | nil => simp [collect]
    | cons m l ih =>
      simp only [collect,List.map_cons,List.sum_cons,Nat.cast_add,List.countP_cons,test,
        decide_eq_true_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,sum_add_distrib] at ih ⊢
      rw [ih]
      simp [mem_range,h,add_comm]
  have g := Regular.sum (L:=L) (range K)
    (p:=fun i a => (i:ℝ) * (sizes 1 a).countP (test i))
    (f:=fun i => (i:ℝ)*L.rate (event (test i))) fun i _ => (regular_event L (test i)).mul _
  unfold HasRate
  simp_rw [v]
  exact ⟨_,g⟩

theorem rounded_rate (L : Limit) {f : ℕ → ℕ} {k K : ℕ} (e : 0 < k)
    (h : ∀ m, f m*k ≤ m+K ∧ m ≤ f m*k+K) : HasRate L f := by
  let u (m : ℕ) := f m*k + K - (m-2)
  obtain ⟨r,a⟩ := bounded_rate (f:=u) (K:=K+K+3) L (fun m => by have := h m; unfold u; omega)
  obtain ⟨v,b⟩ := bounded_rate (f:=fun _ => K) (K:=K+1) L (fun _ => by omega)
  have q := ((a.add (regular_excess L)).sub b).mul (k:ℝ)⁻¹
  have w (l : List ℕ) : collect u l+excess l=collect f l*k+collect (fun _ => K) l := by
    induction l with
    | nil => simp [collect,excess]
    | cons m l ih =>
      simp only [collect,excess,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
      have g : u m+(m-2)=f m*k+K := by unfold u; have := h m; omega
      omega
  have y (l : List ℕ) :
      (k:ℝ)⁻¹*((collect u l:ℝ)+excess l-collect (fun _ => K) l)=collect f l := by
    have g := congrArg (Nat.cast (R:=ℝ)) (w l)
    simp only [Nat.cast_add,Nat.cast_mul] at g
    rw [g,add_sub_cancel_right,mul_comm (collect f l:ℝ),
      inv_mul_cancel_left₀ (by exact_mod_cast e.ne')]
  simp_rw [y] at q
  exact ⟨_,q⟩

end

end HP3D.Profile.Runs.Depth
