module

public import SquareHP.Generator

/-! Discard a group if either neighboring block is expensive on one of
    the inner rows, or the inclusive gap between their codes is expensive. -/
@[expose] public section
namespace SquareHP.Rails.Grid
variable {n k : ℕ} (G : Grid n k) (base g t : ℕ)

def startGroup (j : ℕ) := (G 1).holder (codePos base g j 3)
def endGroup (j : ℕ) := (G 1).holder (codePos base g (j+1) 0)
def gapRange (j : ℕ) := Finset.Ico (G.startGroup base g j) (G.endGroup base g j+1)
noncomputable def badCodes := G.lost 1 base g t ∪ G.lost 3 base g t
noncomputable def crowdedGaps := (Finset.range t).filter fun j =>
  j ∉ G.badCodes base g t ∧ g ≤ 4*G.charge (G.gapRange base g j)
noncomputable def reject := (G.badCodes base g t ∪ (G.badCodes base g t).image (· - 1)) ∪
  G.crowdedGaps base g t

variable {base g t} {j m : ℕ}

theorem not_bad (r : Fin 5) (which : r = 1 ∨ r = 3)
    (p : j ≤ t) (u : j ∉ G.badCodes base g t) :
    4*G.charge (G.marks r base g j) < g := by
  by_contra! large
  have mem : j ∈ G.lost r base g t :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),large⟩
  apply u
  rcases which with rfl|rfl
  · exact Finset.mem_union_left _ mem
  · exact Finset.mem_union_right _ mem

theorem gap_order (frame : G.Framed 1 base g t) (lt : j < m) (b : m ≤ t)
    (u : m ∉ G.badCodes base g t) :
    G.endGroup base g j < G.startGroup base g m := by
  have le : codePos base g (j+1) 0 ≤ codePos base g m 0 := by
    unfold codePos
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have a := (frame _ (show j+1 ≤ t by omega) 0 (by decide)).ordered
    (frame m b 0 (by decide)) le
  exact a.trans_lt (G.increasing 1 frame b (G.not_bad 1 (.inl rfl) b u)
    (by decide : 0 < 3) le_rfl)

theorem reject_bound (one : G.Framed 1 base g t) (three : G.Framed 3 base g t) :
    (G.reject base g t).card * g ≤ 100*(n-k) := by
  let J := G.crowdedGaps base g t
  have cross {j m} (a : m ∈ J) (lt : j < m) :
      Disjoint (G.gapRange base g j) (G.gapRange base g m) := by
    obtain ⟨b,d,_⟩ := Finset.mem_filter.mp a
    have z := G.gap_order one lt (Finset.mem_range.mp b).le d
    apply Finset.disjoint_left.mpr
    intro i x y
    have := (Finset.mem_Ico.mp x).2
    have := (Finset.mem_Ico.mp y).1
    omega
  have sep : (↑J : Set ℕ).PairwiseDisjoint (G.gapRange base g) := by
    intro j a m b ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact cross b lt
    · exact (cross a lt).symm
  have sub (j) (a : j ∈ J) : G.gapRange base g j ⊆ Finset.range (k-1) := by
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp a).1
    have b : G.endGroup base g j + 1 < k := (one (j+1) hj 0 (by decide)).1
    intro i h
    have := (Finset.mem_Ico.mp h).2
    exact Finset.mem_range.mpr (by omega)
  have high := G.expensive sep sub (g := g) (fun _ a => (Finset.mem_filter.mp a).2.2)
  have code : (G.badCodes base g t).card*g ≤ 40*(n-k) := by
    have c := Nat.mul_le_mul_right g (Finset.card_union_le (G.lost 1 base g t) (G.lost 3 base g t))
    rw [Nat.add_mul] at c
    have := G.lost_size 1 base g one
    have := G.lost_size 3 base g three
    unfold badCodes
    omega
  let D := G.badCodes base g t
  have le : (G.reject base g t).card ≤ D.card+D.card+J.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)) _)
  have e := Nat.mul_le_mul_right g le
  rw [Nat.add_mul,Nat.add_mul] at e
  unfold D at e
  omega

theorem admitted (hj : j < t) (ok : j ∉ G.reject base g t) :
    j ∉ G.badCodes base g t ∧ j+1 ∉ G.badCodes base g t ∧
    4*G.charge (G.gapRange base g j) < g := by
  have a : j ∉ G.badCodes base g t := fun h => ok (Finset.mem_union_left _
    (Finset.mem_union_left _ h))
  refine ⟨a,fun b => ok (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j+1,b,rfl⟩))),?_⟩
  by_contra! high
  exact ok (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hj,a,high⟩))

end SquareHP.Rails.Grid
