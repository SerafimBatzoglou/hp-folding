module

public import FccHP.Payment
public import FccHP.Optimum

/-! Incidence identity and defect bound for the score of any FCC fold.
We keep all identities integral and move all negative terms across the equality. -/
@[expose] public section
namespace FccHP
variable {w : Word} {i j : Idx w}

def prevH (i : Idx w) := (hs w).filter fun j => j.val + 1 = i.val
def bonded (i : Idx w) := (hs w).filter (Along i)

/-- An H run begins at an H index with no immediately preceding H. -/
def runs (w : Word) := ((hs w).filter fun i => prevH i = ∅).card

theorem predecessors (w : Word) :
    (∑ i ∈ hs w, (prevH i).card) + runs w = (hs w).card := by
  have one : (hs w).card = ∑ _ ∈ hs w, (1 : ℕ) := by simp
  have rr : runs w = ∑ _ ∈ (hs w).filter (fun i => prevH i = ∅), (1 : ℕ) := by
    simp [runs]
  rw [rr, Finset.sum_filter, ← Finset.sum_add_distrib, one]
  apply Finset.sum_congr rfl
  intro i _
  have le : (prevH i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have x := (Finset.mem_filter.mp ha).2
    have y := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by omega)
  split
  · rename_i h
    simp [h]
  · rename_i h
    have n := mt Finset.card_eq_zero.mp h
    omega

theorem sum_bonded (w : Word) :
    (∑ i ∈ hs w, (bonded i).card) + 2 * runs w = 2 * (hs w).card := by
  let s (i j : Idx w) := if j.val + 1 = i.val then 1 else (0 : ℕ)
  have one (a : Finset (Idx w)) : a.card = ∑ _ ∈ a, (1 : ℕ) := by simp
  have prev (i : Idx w) : (prevH i).card = ∑ j ∈ hs w, s i j := by
    rw [one,prevH,Finset.sum_filter]
  have both (i : Idx w) : (bonded i).card =
      (∑ j ∈ hs w, s i j) + ∑ j ∈ hs w, s j i := by
    rw [one, bonded, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold s Along
    split_ifs <;> omega
  simp_rw [both]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => s j i)]
  have p := predecessors w
  simp_rw [prev] at p
  omega

namespace Fold
variable (f : Fold w)

theorem h_neighbors (i : Idx w) :
    star (f.pos i) ∩ f.black = (bonded i ∪ f.mates i).image f.pos := by
  ext x
  simp only [Finset.mem_inter, mem_star,black,Finset.mem_image,Finset.mem_union,
    bonded,Finset.mem_filter,mem_mates]
  constructor
  · rintro ⟨a,j,h,rfl⟩
    exact ⟨j,by by_cases t : Along i j
                · exact Or.inl ⟨h,t⟩
                · exact Or.inr ⟨h,t,a⟩,rfl⟩
  · rintro ⟨j,(⟨h,t⟩|⟨h,_,a⟩),rfl⟩
    · exact ⟨f.adj_of_along t,j,h,rfl⟩
    · exact ⟨a,j,h,rfl⟩

theorem contact_star (h : i ∈ hs w) :
    (f.opps (f.pos i)).card + ((bonded i).card + (f.mates i).card) = 12 := by
  have eq : f.opps (f.pos i) = star (f.pos i) \ f.black := by
    ext x
    simp only [mem_opps, Opp, f.black_pos.mpr h, true_iff, Finset.mem_sdiff, mem_star]
  have dis : Disjoint (bonded i) (f.mates i) := by
    apply Finset.disjoint_left.mpr
    intro j b m
    exact (f.mem_mates.mp m).2.1 (Finset.mem_filter.mp b).2
  have a := Finset.card_sdiff_add_card_inter (star (f.pos i)) f.black
  rw [f.h_neighbors, Finset.card_image_of_injective _ f.unique,
    Finset.card_union_of_disjoint dis, card_star, ← eq] at a
  exact a

theorem boundary_score :
    f.boundary + 2 * f.score = 10 * (hs w).card + 2 * runs w := by
  have e := Finset.sum_congr (s₁ := hs w) rfl (fun _ h => f.contact_star h)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, f.sum_mates, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id] at e
  rw [boundary, black, Finset.sum_image f.unique.injOn]
  have b := sum_bonded w
  omega

theorem score_le : f.score ≤ 6 * (hs w).card := by
  have le : runs w ≤ (hs w).card := Finset.card_filter_le _ _
  have b := f.boundary_score
  omega

/-- Exact signed ceiling identity, scaled by four. All listed statistics
except the score and deficit are functions of the input word alone. -/
theorem budget :
    f.deficit + 4 * f.score + 6 * marksCount w =
    20 * (hs w).card + 4 * runs w + 3 * doubleCount w := by
  have b := f.boundary_score
  have d := f.deficit_boundary
  omega

theorem bad_score :
    f.bad.card + 4 * f.score + 6 * marksCount w ≤
    20 * (hs w).card + 4 * runs w + 3 * doubleCount w := by
  rw [← f.budget]
  have h := f.bad_bound
  omega

end Fold

/-- Approximation transfer to the physical loss, for arbitrary positive denominator b.
The comparison fold need not be optimal. -/
theorem Approx.budget {f : Fold w} {a b : ℕ} (h : Approx f a b) (witness : Fold w) :
    b * f.deficit ≤ b * witness.deficit + a * (24 * (hs w).card) := by
  have step := (Nat.mul_le_mul_left b witness.le_optimum).trans h.2
  rw [Nat.add_mul] at step
  have le := Nat.mul_le_mul_left a f.score_le
  have eq := congrArg (b * ·) (f.budget.trans witness.budget.symm)
  simp only [Nat.mul_add, ← Nat.mul_assoc b 4, Nat.mul_comm b 4, Nat.mul_assoc 4 b] at eq
  rw [← Nat.mul_assoc a 6, Nat.mul_comm a 6, Nat.mul_assoc 6 a] at le
  rw [← Nat.mul_assoc a 24, Nat.mul_comm a 24, Nat.mul_assoc 24 a]
  omega

end FccHP
