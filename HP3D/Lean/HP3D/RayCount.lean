module

public import HP3D.Rays

/-! Count the first eleven flags of each outward ray. A ray that
hits an ordinary end pays at most ten there. Unused starting sites
return one unit, leaving the coefficient nine. -/
@[expose] public section
namespace HP3D.Upper.Lines

open Finset
variable {α : Type} [DecidableEq α] (L : Lines α)

theorem sum_le {a : Finset α} (f : ℕ → Finset α)
    (sub : ∀ i, f i ⊆ L.reach i) (lim : ∀ i, f i ⊆ a) (n : ℕ) :
    ∑ i ∈ range n, (f i).card ≤ a.card := by
  have d : (↑(range n) : Set ℕ).PairwiseDisjoint f :=
    fun i _ j _ ne => Finset.disjoint_left.mpr fun _ p q =>
      ne (L.disjoint (sub i p) (sub j q))
  rw [← Finset.card_biUnion d]
  exact card_le_card (biUnion_subset.mpr (fun i _ => lim i))

theorem available :
    (∑ i ∈ range 11, (L.reach i).card) + L.last.card ≤ L.all.card := by
  have a := L.sum_le L.reach (fun _ => Finset.Subset.refl _) L.avoid_first 11
  have sub : L.first ⊆ L.all := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  rw [Finset.card_sdiff_of_subset sub,L.first_last] at a
  have := card_le_card sub
  rw [L.first_last] at this
  omega

theorem ordinary :
    (∑ i ∈ range 11, (10-i)*(L.bad i).card) ≤ 10*L.last.card := by
  have a := L.sum_le L.bad (fun _ => inter_subset_left) (fun _ => inter_subset_right) 11
  refine le_trans ?_ (Nat.mul_le_mul_left 10 a)
  rw [mul_sum]
  exact sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)

def work (i : ℕ) :=
  (L.reach i).card + (10-i)*(L.bad i).card + (10-i)*(L.good i).card

theorem charge (n : ℕ) (hn : n ≤ 11) :
    (∑ i ∈ range n, L.work i) + (11-n)*(L.reach n).card = 11*L.start.card := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega)]
    have t := L.split_count n
    have eq := congrArg ((10-n)*·) t
    simp only [mul_add] at eq
    rw [show 11-n = 10-n+1 by omega,add_mul,one_mul,
      show 11-(n+1) = 10-n by omega,work]
    omega

theorem count : 11*L.start.card ≤ L.all.card + 9*L.last.card +
    ∑ i ∈ range 11, (10-i)*(L.good i).card := by
  have h := L.charge 11 le_rfl
  simp only [work,sum_add_distrib] at h
  have := L.ordinary
  have := L.available
  omega

end HP3D.Upper.Lines
