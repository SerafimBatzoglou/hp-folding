module

public import SquareFold.SharedPack
public import SquareFold.TwoPeaks

/-! Removing the first site of every live part leaves the same
excess over a limit reduced by one. -/
@[expose] public section
namespace SquareFold.Large

def sharedPairs (E F P Q H K h c u v : ℤ) :=
  runPairs (shared (E-P).toNat (H-1).toNat (h-1).toNat u.toNat)
    (shared (F-Q).toNat (K-1).toNat (c-1).toNat v.toNat)

namespace Parts
variable {xs ys : List ℕ} {h c u v E F : ℤ} {H K : ℕ}

theorem excess_peel (xs : List ℕ) (p : 0 < H) :
    excess (H-1) (peel xs) = excess H xs := by
  simp only [excess,peel,List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  omega

theorem shared_size (e : E ≤ (xs.sum:ℤ)) (limit : ((excess H xs).sum : ℤ) ≤ u) :
    E ≤ xs.length*(H:ℤ)+u := by
  have h (zs : List ℕ) : rowMins H zs ≤ zs.length * H := by
    induction zs with
    | nil => simp [rowMins]
    | cons a zs ih =>
      rw [List.length_cons,Nat.succ_mul]
      simp only [rowMins,List.map_cons,List.sum_cons] at *
      omega
  have size := h xs
  have := split_sum xs H
  rw [← Nat.cast_mul]
  omega

theorem shared_estimate (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (p : 0 < H) (q : 0 < K)
    (l : ((excess H xs).sum : ℤ) ≤ u) (r : ((excess K ys).sum : ℤ) ≤ v) :
    E ≤ xs.length*(H:ℤ)+u ∧ F ≤ ys.length*(K:ℤ)+v ∧
    (xs.length:ℤ)*ys.length + sharedPairs E F xs.length ys.length H K h c u v
      ≤ (runPairs xs ys:ℤ) := by
  refine ⟨shared_size e l,shared_size f r,?_⟩
  have strip := (x.raising (le_max_left h c)).strip (y.raising (le_max_right h c))
  rw [strip,← Nat.cast_mul,← Nat.cast_add]
  apply Int.ofNat_le.mpr
  apply Nat.add_le_add_left
  unfold sharedPairs
  rw [show ((H:ℤ)-1).toNat = H-1 by omega,show ((K:ℤ)-1).toNat = K-1 by omega]
  apply shared_both x.peeled_cap _ _ y.peeled_cap
  · have := y.rest; omega
  · rw [excess_peel ys q]; omega
  · have := x.rest; omega
  rw [excess_peel xs p]; omega

end Parts
end SquareFold.Large
