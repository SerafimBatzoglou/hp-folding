module

public import SquareFold.DualCutTail

/-! Compare the two readings of the target-29 bound. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (cap29)
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

def CapDemand (rev : Bool) (A B : Finset (Idx w)) (z : ℤ) : Prop :=
  z < 29 → 19 ≤ (B.card:ℤ)-units B →
    ∀ u ∈ armB rev B, (outX rev A B u:ℤ) ≤ cap29 (B.card-units B) (isolated A B).card (lost A B)

theorem CapDemand.raise (h : CapDemand rev A B z) (le : z ≤ z') :
    CapDemand rev A B z' := fun low => h (le.trans_lt low)

theorem cap_demand (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, CapDemand rev (arms w c).1 (arms w c).2 (score c f) := by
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
  by_cases many : 19 ≤ (B.card:ℤ)-units B
  case neg => exact ⟨line w,fun _ h => (many h).elim⟩
  have mc : 19 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap29 s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  refine ⟨Drawing.restoreWalk rev f,?_⟩
  change CapDemand rev A B _
  intro hi _
  unfold score at hi
  rw [Drawing.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 29
    omega))

def CapPrices (A B : Finset (Idx w)) (z : ℤ) := ∀ rev, CapDemand rev A B z

theorem cap_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, CapPrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := cap_demand w c false
  obtain ⟨g,b⟩ := cap_demand w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
