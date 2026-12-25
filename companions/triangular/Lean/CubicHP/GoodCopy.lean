module

public import CubicHP.PrefixPacking

/-! Pigeonhole the actual restricted packings of the requested
    threshold, with no divisibility hypothesis on the recovery ratio. -/
@[expose] public section
namespace CubicHP.Threshold

variable {J : ℕ} {s : Fin J → ℕ} {q r : ℕ}
def unpack (r : ℕ) (G : ∀ i, Graph (s i)) (p : Finset (EdgeTriple (total r s)))
    (i : Fin J) (a : Fin (count r s i)) : Finset (EdgeTriple (s i)) :=
  (combine r G).restrict p ⟨i,a⟩

theorem good_copy (G : ∀ i, Graph (s i)) (k : Fin J)
    {p : Finset (EdgeTriple (total r s))} (ok : (combine r G).union.Packing p)
    (few : q * (total r s - p.card) < weight r s k) :
    ∃ a, (G k).Packing (unpack r G p k a) ∧ q*(s k - (unpack r G p k a).card) < s k := by
  let lost (i : Fin J) (a : Fin (count r s i)) := s i - (unpack r G p i a).card
  have all : (∑ i, ∑ a, lost i a) = total r s - p.card := by
    have eq := (combine r G).sum_loss (copy_size r s) ok
    rw [Fintype.sum_sigma] at eq
    exact eq
  have one : (∑ a, lost k a) ≤ total r s - p.card := by
    rw [← all]
    exact Finset.single_le_sum (f := fun i => ∑ a, lost i a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have cmp : (∑ a, q * lost k a) < ∑ _a : Fin (count r s k), s k := by
    rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact (Nat.mul_le_mul_left q one).trans_lt few
  obtain ⟨a,_,h⟩ := Finset.exists_lt_of_sum_lt cmp
  exact ⟨a,(combine r G).local_packing ok ⟨k,a⟩,h⟩

end CubicHP.Threshold
