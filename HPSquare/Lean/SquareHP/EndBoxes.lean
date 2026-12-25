module

public import SquareHP.Strip

/-! Count all offending retained origins together, before grouping
    by piece. The two ends need not be disjoint. -/
@[expose] public section
namespace SquareHP.Strip

def ends : Finset (Bool × ℤ × ℤ) :=
  Finset.univ ×ˢ (Finset.Ico 0 195 ×ˢ Finset.Ico 0 171)

theorem ends_card : ends.card = 66690 := by
  rw [ends,Finset.card_product,Finset.card_product,Int.card_Ico,Int.card_Ico,Finset.card_univ]
  rfl

def tag (Q Z b : ℤ) (p : Site) : Bool × ℤ × ℤ :=
  let left := decide (p.1 < 2100*Z)
  (left, ((if left then p.1 else Q-p.1)+1201*Z)/b, (p.2+1726*Z)/b)

variable {Q Z b : ℤ} {p q : Site}

theorem tag_mem (pos : 0 < b) (width : 3301*Z ≤ 195*b) (height : 2902*Z < 171*b)
    (g : Range Q Z p) (e : ¬Safe Q Z p) : tag Q Z b p ∈ ends := by
  unfold Range at g
  unfold Safe at e
  have bin (x n : ℤ) (l : 0 ≤ x) (r : x < n*b) : x/b ∈ Finset.Ico 0 n :=
    Finset.mem_Ico.mpr ⟨Int.ediv_nonneg l pos.le,(Int.ediv_lt_iff_lt_mul pos).mpr r⟩
  simp only [ends,tag,Finset.mem_product,Finset.mem_univ,true_and,decide_eq_true_eq]
  constructor
  · apply bin <;> split <;> omega
  · apply bin <;> omega

attribute [local irreducible] ends

theorem bin_width (pos : 0 < b) {a c : ℤ} (h : a/b = c/b) :
    a-c < b ∧ c-a < b := by
  have i := Int.ediv_mul_le a pos.ne'
  have j := Int.ediv_mul_le c pos.ne'
  have k := Int.lt_ediv_add_one_mul_self a pos
  have l := Int.lt_ediv_add_one_mul_self c pos
  rw [h] at i k
  rw [add_mul,one_mul] at k l
  omega

theorem tag_close (pos : 0 < b) (e : tag Q Z b p = tag Q Z b q) : supDist p q < b := by
  simp only [tag,Prod.ext_iff] at e
  obtain ⟨i,j,k⟩ := e
  rw [i] at j
  have := bin_width pos j
  have := bin_width pos k
  unfold supDist
  cases h : decide (q.1 < 2100*Z) <;> simp only [h,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem count_tags {ι : Type} {D : Finset ι} (v : ι → Site) (pos : 0 < b)
    (E : Finset (Bool × ℤ × ℤ)) (inside : ∀ i ∈ D, tag Q Z b (v i) ∈ E)
    (apart : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → b ≤ supDist (v i) (v j)) : D.card ≤ E.card := by
  apply Finset.card_le_card_of_injOn (fun i => tag Q Z b (v i))
  · exact fun i h => inside i h
  intro i hi j hj same
  exact by_contra fun n => (tag_close pos same).not_ge (apart i hi j hj n)

theorem end_count {ι : Type} {D : Finset ι} (v : ι → Site)
    (pos : 0 < b) (width : 3301*Z ≤ 195*b) (height : 2902*Z < 171*b)
    (whereabouts : ∀ i ∈ D, Range Q Z (v i) ∧ ¬Safe Q Z (v i))
    (apart : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → b ≤ supDist (v i) (v j)) :
    D.card ≤ 66690 := by
  rw [← ends_card]
  exact count_tags (Q := Q) (Z := Z) v pos ends
    (fun i h => tag_mem (Q := Q) (p := v i) pos width height (whereabouts i h).1 (whereabouts i h).2) apart

end SquareHP.Strip
