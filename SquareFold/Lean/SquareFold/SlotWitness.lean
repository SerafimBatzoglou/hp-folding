module

public import SquareFold.SlotTail

/-! Choose the fullest bin before drawing. This makes the cap
simultaneous for all bins in the reading. Keep the strong form
of the two-run comparison on the actual centers. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (slotCap)
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

def FreePrice (rev : Bool) (A B : Finset (Idx w)) (z : ℤ) :=
  (lengthsX rev A B).length = 2 →
    ∀ W : ℤ, z < W → W ≤ 2*((B.card:ℤ)-units B) →
      ((free rev A B).card:ℤ) ≤ allowance W (B.card-units B)

theorem free_price (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, FreePrice rev (arms w c).1 (arms w c).2 (score c f) := by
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
  by_cases two : (lengthsX rev A B).length = 2
  case neg => exact ⟨line w,fun h => (two h).elim⟩
  obtain ⟨u,v,uv,labels⟩ := two_labels two
  obtain ⟨a,g⟩ := groups (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) rev
  obtain ⟨f,h⟩ := two_blocks (b := Sites.board rev (selected w c))
    (tight_sites s d rev) a g u v (by
      intro x hx y hy
      obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
      obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
      obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
      obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
      exact split_order d uv labels j i (iff_of_true q p)) (by
      intro x hx y hy
      obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
      obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
      obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
      obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
      exact split_order d uv labels j i (iff_of_false q p))
  refine ⟨Drawing.restoreWalk rev f,?_⟩
  change FreePrice rev A B _
  intro _ W low many
  unfold score at low
  rw [Drawing.restore_paid] at low
  have eq : (B.card:ℤ)-units B = (mids rev B).card := by have := mid_count rev B; omega
  rw [eq] at many ⊢
  have := h W (by change (paid f (Drawing.readSites rev (selected w c)):ℤ) < W; omega) many
  exact this

def SlotDemand (rev : Bool) (A B : Finset (Idx w)) (z : ℤ) : Prop :=
  z < 41 → 21 ≤ (B.card:ℤ)-units B →
    ((lengthsX rev A B).length = 2 → ((free rev A B).card:ℤ) ≤ allowance 41 (B.card-units B)) ∧
    ∀ u ∈ armB rev B, (outX rev A B u:ℤ) ≤ slotCap (B.card-units B) (isolated A B).card (lost A B)

theorem SlotDemand.raise (h : SlotDemand rev A B z) (le : z ≤ z') :
    SlotDemand rev A B z' := fun low => h (le.trans_lt low)

theorem slot_demand (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, SlotDemand rev (arms w c).1 (arms w c).2 (score c f) := by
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
  by_cases many : 21 ≤ (B.card:ℤ)-units B
  case neg => exact ⟨line w,fun _ h => (many h).elim⟩
  have mc : 21 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  obtain ⟨g,j⟩ := free_price w c rev
  refine ⟨selectFold c g (Drawing.restoreWalk rev f),?_⟩
  change SlotDemand rev A B _
  rw [select_score]
  intro low _
  obtain ⟨lo,hi⟩ := max_lt_iff.mp low
  refine ⟨fun two => j two 41 lo (by change 41 ≤ 2*((B.card:ℤ)-units B); omega),?_⟩
  unfold score at hi
  rw [Drawing.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 41
    omega))

def SlotPrices (A B : Finset (Idx w)) (z : ℤ) := ∀ rev, SlotDemand rev A B z

theorem slot_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, SlotPrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := slot_demand w c false
  obtain ⟨g,b⟩ := slot_demand w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
