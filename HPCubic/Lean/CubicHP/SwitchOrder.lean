module

public import CubicHP.SwitchPrices

/-! Locate the two mixed readings in the same linear order. A final
even site is included as a possible wraparound switch. It will always
be discarded, so no physical interval across the ends is required. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier
noncomputable section
open Finset Circle
open scoped Classical

def active (p : ℕ → Prop) (n : ℕ) :=
  (range n).filter fun j => p j ∧ j+1 < n ∧ ¬p (j+1)

theorem active_sum (p : ℕ → Prop) (n : ℕ) :
    invoices p n = ∑ j ∈ active p n, bill p n j := by
  rw [active,sum_filter]
  unfold invoices
  apply sum_congr rfl
  intro j _
  by_cases e : p j ∧ j+1 < n ∧ ¬p (j+1)
  · rw [ite_eq_left e]
  rw [ite_eq_right e,bill,ite_eq_right e]

def origin (w : Word) (k : ℕ) :=
  if pivot w ≤ k then k - pivot w else size w + k - pivot w

def linear (w : Word) :=
  (range (size w)).filter fun k => Retain.stamp w k % 2 = 0 ∧
    (k+1 = size w ∨ Retain.stamp w (k+1) % 2 = 1)

def left (w : Word) := (LocalPlan.plans w).cut w
def right (w : Word) := (LocalPlan.plans w).other w

def fee (w : Word) (k : ℕ) :=
  let j := origin w k
  if j < left w then bill (primary w) (left w) j
  else bill (opposite w) (right w) (size w-2-j)

variable {w : Word} {j k : ℕ}

theorem split (w : Word) : left w + right w = size w := (LocalPlan.plans w).split w

theorem origin_rank (h : j < size w) : origin w (rank w j) = j := by
  have := pivot_le w
  unfold origin rank
  split_ifs <;> omega

theorem rank_linear (h : j+1 < size w) (a : primary w j) (b : ¬primary w (j+1)) :
    rank w j ∈ linear w := by
  have l := rank_lt (show j < size w by omega)
  unfold primary at a b
  rw [parity] at a b
  refine mem_filter.mpr ⟨mem_range.mpr l,a,?_⟩
  by_cases e : rank w j + 1 = size w
  · exact Or.inl e
  have t : rank w (j+1) = rank w j + 1 := by
    have := pivot_le w
    unfold rank at *
    split_ifs at * <;> omega
  rw [t] at b
  exact Or.inr (by omega)

def backRank (w : Word) (j : ℕ) := rank w (size w-2-j)

theorem forward_image (a : j ∈ active (primary w) (left w)) :
    rank w j ∈ linear w ∧ origin w (rank w j) = j ∧
      fee w (rank w j) = bill (primary w) (left w) j := by
  obtain ⟨_,x,l,y⟩ := mem_filter.mp a
  have := split w
  have e := origin_rank (w := w) (j := j) (by omega)
  exact ⟨rank_linear (by omega) x y,e,by simp [fee,e,show j < left w by omega]⟩

theorem backward_image (a : j ∈ active (opposite w) (right w)) :
    backRank w j ∈ linear w ∧ origin w (backRank w j) = size w-2-j ∧
      fee w (backRank w j) = bill (opposite w) (right w) j := by
  obtain ⟨_,x,l,y⟩ := mem_filter.mp a
  have := split w
  let t := size w-2-j
  have lt : t+1 < size w := by unfold t; omega
  have z : primary w t := by
    by_contra e
    have c := (switch (show t < size w by omega)).mpr e
    rw [show size w-1-t = j+1 by unfold t; omega] at c
    exact y c
  have u : ¬primary w (t+1) :=
    (switch lt).mp (by rw [show size w-1-(t+1) = j by unfold t; omega]; exact x)
  have e : origin w (backRank w j) = t := origin_rank (show t < size w by omega)
  refine ⟨rank_linear lt z u,e,?_⟩
  simp only [fee,e,ite_eq_right (show ¬t < left w by unfold t; omega)]
  rw [show size w-2-t = j by unfold t; omega]

theorem linear_bound (w : Word) : switches w ≤ ∑ k ∈ linear w, fee w k := by
  let a := active (primary w) (left w)
  let b := active (opposite w) (right w)
  have la (j) (h : j ∈ a) := (mem_filter.mp h).2.2.1
  have lb (j) (h : j ∈ b) := (mem_filter.mp h).2.2.1
  have := split w
  have x : Set.InjOn (rank w) ↑a := by
    intro i hi j hj e
    have l := (forward_image hi).2.1
    rw [e,(forward_image hj).2.1] at l
    exact l.symm
  have y : Set.InjOn (backRank w) ↑b := by
    intro i hi j hj e
    have l := (backward_image hi).2.1
    rw [e,(backward_image hj).2.1] at l
    have := lb i hi
    have := lb j hj
    omega
  have disj : Disjoint (a.image (rank w)) (b.image (backRank w)) := by
    apply disjoint_left.mpr
    intro _ hi hj
    obtain ⟨i,u,rfl⟩ := mem_image.mp hi
    obtain ⟨j,v,e⟩ := mem_image.mp hj
    have z := (backward_image v).2.1
    rw [e,(forward_image u).2.1] at z
    have := la i u
    have := lb j v
    omega
  have sub : a.image (rank w) ∪ b.image (backRank w) ⊆ linear w := by
    intro k hk
    rcases mem_union.mp hk with h|h
    · obtain ⟨j,u,rfl⟩ := mem_image.mp h
      exact (forward_image u).1
    obtain ⟨j,u,rfl⟩ := mem_image.mp h
    exact (backward_image u).1
  apply le_trans _ (sum_le_sum_of_subset (f := fee w) sub)
  change invoices (primary w) (left w) + invoices (opposite w) (right w) ≤ _
  rw [sum_union disj,sum_image x,sum_image y,active_sum,active_sum]
  exact le_of_eq (congrArg₂ Nat.add
    (sum_congr rfl fun _ h => (forward_image h).2.2.symm)
    (sum_congr rfl fun _ h => (backward_image h).2.2.symm))

end
end CubicHP.Ratio.Frontier
