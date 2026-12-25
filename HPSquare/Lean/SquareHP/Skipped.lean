module

public import SquareHP.Spacers

/-! A strictly increasing list of retained zero-based ranks. Each step
    between consecutive columns covers at least one spacer. -/
@[expose] public section
namespace SquareHP.Rails

structure RankList (n k : ℕ) where
  atCol : ℕ → ℕ
  bound : ∀ i, i < k → atCol i < n
  strict : ∀ i j, i < j → j < k → atCol i < atCol j

namespace RankList
variable {n k : ℕ} (R : RankList n k)

def skipped (i : ℕ) := R.atCol (i+1) - R.atCol i - 1
def spent (t : ℕ) := ∑ j ∈ Finset.range t, R.skipped j

theorem prefix_count {t : ℕ} (h : t < k) :
    R.atCol t = R.atCol 0 + t + R.spent t := by
  induction t with
  | zero => simp [spent]
  | succ t ih =>
    have a := R.strict t (t+1) (by omega) h
    have b := ih (by omega)
    have e : R.spent (t+1) = R.spent t + R.skipped t := Finset.sum_range_succ _ _
    rw [e,skipped]
    omega

theorem total : R.spent (k-1) ≤ n-k := by
  by_cases h : k = 0
  · simp [spent,h]
  have u := R.bound (k-1) (by omega)
  have := R.prefix_count (t := k-1) (by omega)
  omega

theorem spent_mono : Monotone R.spent :=
  monotone_nat_of_le_succ fun i => by
    rw [spent,spent,Finset.sum_range_succ]
    omega

theorem margins (hk : 0 < k) : R.atCol 0 ≤ n-k ∧ k ≤ R.atCol (k-1)+1 := by
  have := R.bound (k-1) (by omega)
  have := R.prefix_count (t := k-1) (by omega)
  omega

def Holds (i a : ℕ) : Prop :=
  i+1 < k ∧ R.atCol i ≤ a ∧ a < R.atCol (i+1)

def holder (a : ℕ) :=
  ((Finset.range k).filter (fun i => R.atCol i ≤ a)).card - 1

theorem find {a : ℕ} (left : R.atCol 0 ≤ a) (right : a < R.atCol (k-1)) :
    R.Holds (R.holder a) a := by
  have hk : 0 < k := by
    by_contra! h
    rw [show k-1 = 0 by omega] at right
    omega
  let U := (Finset.range k).filter (fun i => R.atCol i ≤ a)
  have nz : U.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,left⟩⟩
  obtain ⟨m,hm,maximal⟩ := U.exists_max_image id nz
  have q : ∀ i ∈ U, i ≤ m := maximal
  obtain ⟨hm,le⟩ := Finset.mem_filter.mp hm
  have hi := Finset.mem_range.mp hm
  have eq : U = Finset.range (m+1) := by
    ext i
    rw [Finset.mem_range]
    constructor
    · intro h
      exact Nat.lt_succ_of_le (q i h)
    · intro h
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|l
      · rwa [e]
      · exact (R.strict i m l hi).le.trans le
  have e : R.holder a = m := by
    change U.card - 1 = m
    rw [eq,Finset.card_range,Nat.add_sub_cancel]
  rw [e]
  have next : m+1 < k := by
    by_contra! h
    rw [show k-1 = m by omega] at right
    omega
  refine ⟨next,le,?_⟩
  by_contra! h
  have := q (m+1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr next,h⟩)
  omega

theorem Holds.offset {R : RankList n k} {i a : ℕ} (h : R.Holds i a) :
    R.atCol 0 + i + R.spent i ≤ a ∧ a ≤ R.atCol 0 + i + R.spent (i+1) := by
  obtain ⟨hi,l,r⟩ := h
  rw [R.prefix_count (t := i) (by omega)] at l
  rw [R.prefix_count hi] at r
  omega

theorem Holds.ordered {R : RankList n k} {i j a b : ℕ}
    (x : R.Holds i a) (y : R.Holds j b) (ab : a ≤ b) : i ≤ j := by
  obtain ⟨hi,l,_⟩ := x
  obtain ⟨_,_,r⟩ := y
  by_contra! h
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ i from h) with e|e
  · rw [e] at r
    omega
  · have := R.strict _ _ e (by omega)
    omega

end RankList
end SquareHP.Rails
