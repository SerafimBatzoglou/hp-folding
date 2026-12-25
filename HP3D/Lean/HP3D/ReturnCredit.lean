module

public import HP3D.ReturnLoss
public import HP3D.ReturnPrices

/-! Every join payment in the run-price proof, allowing uniform errors in the two local free-column frequencies. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section

def payment (k : ℕ) (plus hh : Bool) (i j : Side) : ℝ := pay k plus hh i j

variable {lo v w : ℕ}

theorem within (h : (lo,v,w) ∈ menu) : lo ≤ 1000 := by
  have z := eligible h
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at z
  exact z.1.1

theorem normalized (h : (lo,v,w) ∈ menu) (k : ℕ) (hk : 0 < k) (plus hh : Bool) :
    ((v:ℝ)*k+w*hh.toNat)/1000000 ≤
    (base lo (within h)).reward (base lo (within h)) (payment k plus hh) := by
  have u : ((v:ℝ)*k+w*hh.toNat)*3000^14 ≤ (mean lo (pay k plus hh):ℝ)*1000000 :=
    by exact_mod_cast guarantee h k hk plus hh
  rw [← exact_mean (within h)] at u
  unfold payment
  linarith only [u]

def Available (lo m : ℕ) (δ : ℝ) (s : Rates) :=
  (∀ i ≤ m, (lo:ℝ)/1000 ≤ s.pair i + δ) ∧
  max 0 ((4*(lo:ℝ)-1000)/3000) ≤ s.triple + δ

theorem triple_cast (i j : ℕ) :
    (((i-j:ℕ):ℝ) / 3000) ≤ max 0 (((i:ℝ)-j)/3000) := by
  rcases le_total j i with a|a
  · rw [Nat.cast_sub a]
    exact le_max_right _ _
  rw [Nat.sub_eq_zero_of_le a,Nat.cast_zero,zero_div]
  exact le_max_left _ _


theorem Available.close {m : ℕ} {δ : ℝ} {s : Rates} (a : Available lo m δ s)
    (h : lo ≤ 1000) : (base lo h).Close s m δ := by
  constructor
  · intro i hi
    simp only [base,pair,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [a.1 i hi]
  have u := triple_cast (4*lo) 1000
  simp only [Nat.cast_mul,Nat.cast_ofNat] at u
  exact le_trans u a.2

theorem robust (h : (lo,v,w) ∈ menu) (k : ℕ) (hk : 0 < k) (plus hh : Bool)
    {δ : ℝ} (e : 0 ≤ δ) {s t : Rates} (a : Available lo 7 δ s) (d : Available lo 5 δ t) :
    ((v:ℝ)*k+w*hh.toNat)/1000000 ≤ s.reward t (payment k plus hh) + 56*δ*k := by
  apply (normalized h k hk plus hh).trans
  have u := Rates.reward_loss (p:=payment k plus hh) e
    (show (0:ℝ) ≤ 4*k by positivity) (a.close (within h)) (d.close (within h))
    (fun j _ _ c => Nat.cast_le.mpr (pay_mono k plus hh c le_rfl))
    (fun i _ _ c => Nat.cast_le.mpr (pay_mono k plus hh le_rfl c))
    (fun i j => ⟨Nat.cast_nonneg _,by unfold payment; exact_mod_cast pay_bound k plus hh i j⟩)
  exact u.trans (le_of_eq (by ring))

end

end HP3D.Profile.Runs.Returns
