module

public import HP3D.CompactScanReplay

/-! One common set of normalized pattern weights for all deviations and run capacities. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def weight : LinearCost where
  toFun x := x 0 + x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 21
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' x y := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

def entry (i k : ℕ) := coord (ray i) k

theorem large (i : Fin 74) : 1 ≤ weight (rays ray i) := by
  have a : ∀ j : Fin 74, (1:ℤ) ≤ entry j.val 0 + entry j.val 15 + entry j.val 16 +
      entry j.val 17 + entry j.val 18 + entry j.val 19 + entry j.val 20 + entry j.val 21 :=
    by decide +kernel
  change (1:ℝ) ≤ (entry i.val 0:ℝ) + entry i.val 15 + entry i.val 16 + entry i.val 17 +
    entry i.val 18 + entry i.val 19 + entry i.val 20 + entry i.val 21
  exact_mod_cast a i

theorem exists_weights {p : ArcId → ℝ} (h : Flow p) :
    ∃ c : Fin 74 → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • rays ray i = bundle (col p) :=
  decompose (rays ray) _ weight large (fun _ ok => support h ok)

def count (j : Fin 67) : ℝ := entry j.val 0
def pattern (j : Fin 67) (k : ℕ) : ℝ := (entry j.val k : ℝ)/count j

theorem count_pos (i : Fin 67) : 0 < count i := by
  have a : ∀ j : Fin 67, (0:ℤ) < entry j.val 0 := by decide +kernel
  unfold count
  exact_mod_cast a i

theorem unused (i : Fin 7) (k : Fin 22) :
    0 ≤ rays ray (Fin.natAdd 67 i) k ∧
    (k.val < 15 → rays ray (Fin.natAdd 67 i) k = 0) := by
  have a : ∀ j : Fin 7, ∀ l : Fin 22, 0 ≤ entry (67+j.val) l.val ∧
      (l.val < 15 → entry (67+j.val) l.val = 0) := by decide +kernel
  change 0 ≤ (entry (67+i.val) k.val:ℝ) ∧ (k.val < 15 → (entry (67+i.val) k.val:ℝ) = 0)
  exact ⟨by exact_mod_cast (a i k).1,fun b => by rw [(a i k).2 b,Int.cast_zero]⟩

structure Decomposition (z : ℕ → ℝ) (α : Fin 67 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ α i
  total : ∑ i, α i = z 4
  deviations : ∀ k < 15, ∑ i, α i*pattern i k = Dual.amount z (terms k)
  capacity : ∀ k < 7, ∑ i, α i*pattern i (15+k) ≤ Dual.amount z (terms (15+k))

theorem decomposition {p : ArcId → ℝ} (h : Flow p) :
    ∃ α, Decomposition (col p) α := by
  obtain ⟨c,n,e⟩ := exists_weights h
  let α : Fin 67 → ℝ := fun i => c (Fin.castAdd 7 i)*count i
  have eq (k : Fin 22) : (∑ i, α i*pattern i k.val) +
      ∑ j : Fin 7, c (Fin.natAdd 67 j)*rays ray (Fin.natAdd 67 j) k =
      Dual.amount (col p) (terms k.val) := by
    have b := congrFun e k
    rw [Fin.sum_univ_add (a:=67) (b:=7),Pi.add_apply,Finset.sum_apply,Finset.sum_apply] at b
    rw [← show _ = Dual.amount (col p) (terms k.val) from b]
    apply congrArg (· + _)
    apply sum_congr rfl
    intro i _
    change c (Fin.castAdd 7 i)*count i*((entry i.val k.val:ℝ)/count i) =
      c (Fin.castAdd 7 i)*(entry i.val k.val:ℝ)
    rw [mul_assoc,mul_div_cancel₀ _ (count_pos i).ne']
  have a (k : ℕ) (l : k < 15) :
      ∑ i, α i*pattern i k = Dual.amount (col p) (terms k) := by
    let y : Fin 22 := ⟨k,by omega⟩
    have d := eq y
    have o (i : Fin 7) := (unused i y).2 l
    simpa only [o,mul_zero,sum_const_zero,add_zero] using d
  refine ⟨α,fun i => mul_nonneg (n _) (count_pos i).le,?_,a,?_⟩
  · have t (i : Fin 67) : pattern i 0 = 1 := div_self (count_pos i).ne'
    simpa [t,terms,Dual.amount] using a 0 (by decide)
  intro k l
  let b : Fin 22 := ⟨15+k,by omega⟩
  exact le_trans (le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (n _) (unused i b).1)) (eq b).le

end Scan

end
end HP3D.Profile.Compact
