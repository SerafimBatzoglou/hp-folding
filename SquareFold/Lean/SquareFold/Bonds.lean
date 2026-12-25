module

public import SquareFold.Selection

/-! Section 3.3. Include the backbone HH edges when bounding the total
number of occupied grid edges. Orient each such pair by index parity. -/
@[expose] public section
namespace SquareFold
open SquareHP

variable {w : Word}

def cross (w : Word) := side w true ×ˢ side w false

def bonds (w : Word) := (cross w).filter fun ij => Along ij.1 ij.2

def touching (f : Fold w) := (cross w).filter fun ij => Adj (f.pos ij.1) (f.pos ij.2)

theorem touching_card (f : Fold w) :
    (touching f).card = f.score + (bonds w).card := by
  let bonded := fun ij : Idx w × Idx w => Along ij.1 ij.2
  have union := Finset.card_filter_add_card_filter_not (s := touching f) bonded
  have eq : (touching f).filter bonded = bonds w := by
    ext ij
    simp only [touching,bonds,Finset.mem_filter,bonded]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,f.adj_of_along h.2⟩,h.2⟩⟩
  have rest : ((touching f).filter (fun ij => ¬bonded ij)).card = f.score := by
    have card (s : Finset (Idx w × Idx w)) : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
    rw [card, touching, Finset.sum_filter, Finset.sum_filter, cross,
        Finset.sum_product, ← f.score_side true]
    apply Finset.sum_congr rfl
    intro i hi
    rw [f.mate_count hi]
    apply Finset.sum_congr rfl
    intro j hj
    have h := (mem_side.mp hj).1
    simp only [bonded, f.mem_mates, h, true_and]
    by_cases a : Adj (f.pos i) (f.pos j) <;> by_cases b : Along i j <;> simp [a,b]
  rw [eq,rest] at union
  omega

theorem h_total (w : Word) : (hs w).card = lo w + hi w := by
  rw [← split_side w (smallColor w),Finset.card_union_of_disjoint (disjoint_side _ _),
      small_card,other_card]

theorem cross_bound (f : Fold w) : f.score + (bonds w).card ≤ lo w * hi w := by
  rw [← touching_card]
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [cross,Finset.card_product]
  unfold lo hi
  by_cases e : (side w true).card ≤ (side w false).card
  · rw [min_eq_left e,max_eq_right e]
  · rw [min_eq_right (le_of_not_ge e),max_eq_left (le_of_not_ge e),mul_comm]

end SquareFold
