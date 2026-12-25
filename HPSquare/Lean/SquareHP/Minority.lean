module

public import SquareHP.Optimum
public import SquareHP.Parity

/-! The minority-color upper bound and the exact contact loss at that color.
    The free ends need be polar only for the degree estimate. -/

@[expose] public section
namespace SquareHP
variable {w : Word} {i j : Idx w}

def evenIdx (i : Idx w) : Bool := decide (i.val % 2 = 0)

def side (w : Word) (b : Bool) := (hs w).filter fun i => evenIdx i = b

@[simp] theorem mem_side {b : Bool} :
    i ∈ side w b ↔ i ∈ hs w ∧ evenIdx i = b := Finset.mem_filter

theorem split_side (w : Word) (b : Bool) : side w b ∪ side w (!b) = hs w := by
  ext i
  simp only [Finset.mem_union, mem_side]
  cases b <;> cases evenIdx i <;> simp

theorem disjoint_side (w : Word) (b : Bool) : Disjoint (side w b) (side w (!b)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have e := (mem_side.mp hi).2.symm.trans (mem_side.mp hj).2
  cases b <;> contradiction

namespace Fold
variable (f : Fold w) {b : Bool}

theorem mate_flip (hi : i ∈ side w b) (hj : j ∈ f.mates i) : j ∈ side w (!b) := by
  obtain ⟨hj',_,a⟩ := f.mem_mates.mp hj
  have ne := f.adj_parity a
  refine mem_side.mpr ⟨hj',?_⟩
  rw [← (mem_side.mp hi).2]
  unfold evenIdx
  by_cases e : i.val % 2 = 0
  · have h : j.val % 2 ≠ 0 := by omega
    simp [e,h]
  · have h : j.val % 2 = 0 := by omega
    simp [e,h]

theorem mate_symm (hi : i ∈ hs w) (hj : j ∈ f.mates i) : i ∈ f.mates j := by
  obtain ⟨_,n,a⟩ := f.mem_mates.mp hj
  exact f.mem_mates.mpr ⟨hi,fun h => n (along_symm h), adj_symm a⟩

theorem mate_count (hi : i ∈ side w b) :
    (f.mates i).card = ∑ j ∈ side w (!b), if j ∈ f.mates i then 1 else 0 := by
  have e : (side w (!b)).filter (· ∈ f.mates i) = f.mates i := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨f.mate_flip hi h,h⟩⟩
  rw [← Finset.sum_filter, e]
  simp

theorem mate_sums (b : Bool) :
    ∑ i ∈ side w b, (f.mates i).card = ∑ j ∈ side w (!b), (f.mates j).card := by
  rw [Finset.sum_congr rfl (fun i hi => f.mate_count hi),
      Finset.sum_congr (s₁ := side w (!b)) rfl (fun j hj => f.mate_count hj),
      Bool.not_not, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have eq : j ∈ f.mates i ↔ i ∈ f.mates j :=
    ⟨f.mate_symm (mem_side.mp hi).1,f.mate_symm (mem_side.mp hj).1⟩
  simp only [eq]

theorem score_side (b : Bool) :
    ∑ i ∈ side w b, (f.mates i).card = f.score := by
  have h := Finset.sum_union (disjoint_side w b) (f := fun i => (f.mates i).card)
  rw [split_side, f.sum_mates, ← f.mate_sums] at h
  omega

theorem cross_bound (b : Bool) :
    f.score ≤ (side w b).card * (side w (!b)).card := by
  have h (i : Idx w) (hi : i ∈ side w b) : (f.mates i).card ≤ (side w (!b)).card :=
    Finset.card_le_card fun _ hj => f.mate_flip hi hj
  simpa only [f.score_side, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    using Finset.sum_le_sum h

def gap (b : Bool) := 2 * (side w b).card - f.score

def damaged (b : Bool) := (side w b).filter fun i => (f.mates i).card < 2

theorem score_cap (cap : Capped w) (b : Bool) : f.score ≤ 2 * (side w b).card := by
  have h := Finset.sum_le_sum fun i (hi : i ∈ side w b) => f.degree_le cap (mem_side.mp hi).1
  rw [f.score_side, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm] at h
  exact h

theorem gap_add_score (cap : Capped w) (b : Bool) :
    f.gap b + f.score = 2 * (side w b).card :=
  Nat.sub_add_cancel (f.score_cap cap b)

theorem gap_exact (cap : Capped w) (b : Bool) :
    ∑ i ∈ side w b, (2 - (f.mates i).card) = f.gap b := by
  rw [Finset.sum_tsub_distrib _ (fun _ h => f.degree_le cap (mem_side.mp h).1),
      f.score_side, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm, gap]

theorem damage_bound (cap : Capped w) (b : Bool) : (f.damaged b).card ≤ f.gap b := by
  have one : (f.damaged b).card = ∑ _ ∈ f.damaged b, (1 : ℕ) := by simp
  rw [one, damaged, Finset.sum_filter, ← f.gap_exact cap]
  apply Finset.sum_le_sum
  intro i _
  split <;> omega

end Fold

theorem Approx.gap_bound {f : Fold w} {a d : ℕ} (h : Approx f a d)
    (cap : Capped w) (witness : Fold w) (b : Bool) :
    d * f.gap b ≤ d * witness.gap b + a * (2 * (side w b).card) := by
  have h₁ := (Nat.mul_le_mul_left d witness.le_optimum).trans h.2
  rw [Nat.add_mul] at h₁
  have h₂ := congrArg (d * ·) (f.gap_add_score cap b)
  have h₃ := congrArg (d * ·) (witness.gap_add_score cap b)
  rw [Nat.mul_add] at h₂ h₃
  have h₄ := Nat.mul_le_mul_left a (f.score_cap cap b)
  omega

end SquareHP
