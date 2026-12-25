module

public import SquareFold.BlockBudget

/-! A block and its outside arc need only be separated in circular
order and free of backbone incidences. The existing drawing theorem
then realizes the score with double units taking priority. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Cuts Middle
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {c : ℕ}

def ArcSeparated (rev : Bool) (A B : Finset (Idx w)) : Prop :=
  ∃ u : ℤ, ∀ x ∈ X rev A, ∀ y ∈ X rev B,
    (y < x ∧ (x < u ∨ u ≤ y)) ∨ (x < y ∧ x < u ∧ u ≤ y)

theorem ArcSeparated.mono {U T : Finset (Idx w)}
    (s : ArcSeparated rev A B) (l : U ⊆ A) (r : T ⊆ B) : ArcSeparated rev U T := by
  obtain ⟨u,h⟩ := s
  exact ⟨u,fun _ i _ j => h _ (Finset.image_mono _ l i) _ (Finset.image_mono _ r j)⟩

theorem ArcSeparated.split (s : ArcSeparated rev A B) (ne : (armA rev A).Nonempty) :
    Split (armA rev A) (armB rev B) := by
  obtain ⟨u,h⟩ := s
  apply split_of_order (c := rank (armA rev A) (armB rev B) u) ne
  intro x hx y hy
  have a := Finset.mem_union_left (armB rev B) hx
  have b := Finset.mem_union_right (armA rev A) hy
  rw [earlier b a]
  have i := reflected.mp (head_mem (reflected.mp hy))
  rw [sub_sub_cancel] at i
  have := h x (head_mem hx) y i
  have := rank_at (y := u) a
  have := rank_at (y := u) b
  omega

def blockValue (A B : Finset (Idx w)) : ℤ :=
  let n := min (units A:ℤ) (units B:ℤ)
  n + min n (A.card-units A) + min n (B.card-units B)

theorem block_witness (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2)
    (s : ArcSeparated rev A B) (free : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j) :
    ∃ f : Fold w, blockValue A B ≤ score c f := by
  let n := min (units A) (units B)
  obtain ⟨U,u,_,eu,ku⟩ := chooseA rev n (min_le_left _ _)
  obtain ⟨T,t,_,et,kt⟩ := chooseB rev n (min_le_right _ _)
  obtain ⟨f,e⟩ := Sites.subset_witness (w := w) (c := c) rev (u.trans l) (t.trans r)
  refine ⟨f,?_⟩
  have := limits A
  have := limits B
  have d := (arms_disjoint w c).mono (u.trans l) (t.trans r)
  have no : edges U T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p m
    obtain ⟨i,b⟩ := Finset.mem_filter.mp m
    obtain ⟨a,h⟩ := Finset.mem_product.mp i
    exact free _ (u a) _ (t h) b
  unfold blockValue
  dsimp only
  by_cases ne : (armA rev U).Nonempty
  · have := full_price d ((s.mono u t).split ne) no (e false) (eu.trans et.symm)
    unfold n at *
    omega
  rw [← Finset.card_pos,cardA] at ne
  unfold n at *
  unfold score
  omega

theorem outside_of_score {W k : ℤ} (large : blockTarget W k ≤ units A)
    (few : 2*(units B:ℤ)-B.card ≤ k+2) (low : blockValue A B < W) :
    Outside W k A.card (units A) B.card (units B) :=
  ⟨large,by omega,Int.ofNat_le.mpr (limits A).2,few,by have := limits B; omega,low⟩

end SquareFold.Units
