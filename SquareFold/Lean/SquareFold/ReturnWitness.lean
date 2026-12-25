module

public import SquareFold.ReturnTail
public import SquareFold.SlotWitness

/-! Compare the two readings of the new rank bound. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (cap34)
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

def RanksDemand (rev : Bool) (A B : Finset (Idx w)) (z : ℤ) : Prop :=
  z < 34 → 22 ≤ (B.card:ℤ)-units B →
    ∀ u ∈ armB rev B, (outX rev A B u:ℤ) ≤ cap34 (B.card-units B) (isolated A B).card (lost A B)

theorem RanksDemand.raise (h : RanksDemand rev A B z) (le : z ≤ z') :
    RanksDemand rev A B z' := fun low => h (le.trans_lt low)

theorem rank_demand (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, RanksDemand rev (arms w c).1 (arms w c).2 (score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  have d : Disjoint A B := arms_disjoint w c
  have s : Alignment.Sides A B := Alignment.arm_sides w c
  have un : A ∪ B = selected w c := by
    unfold A B arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  by_cases many : 22 ≤ (B.card:ℤ)-units B
  case neg => exact ⟨line w,fun _ h => (many h).elim⟩
  have mc : 22 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap34 s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  refine ⟨Drawing.restoreWalk rev f,?_⟩
  change RanksDemand rev A B _
  intro hi _
  unfold score at hi
  rw [Drawing.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 34
    omega))

def RanksPrices (A B : Finset (Idx w)) (z : ℤ) := ∀ rev, RanksDemand rev A B z

theorem rank_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, RanksPrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := rank_demand w c false
  obtain ⟨g,b⟩ := rank_demand w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

def FreePrices (A B : Finset (Idx w)) (z : ℤ) := ∀ rev, FreePrice rev A B z

theorem FreePrice.raise (h : FreePrice rev A B z) (le : z ≤ z') : FreePrice rev A B z' :=
  fun two W low => h two W (le.trans_lt low)

theorem free_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, FreePrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := free_price w c false
  obtain ⟨g,b⟩ := free_price w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
