module

public import SquareFold.SlotTail
public import SquareFold.SingleFour
public import SquareFold.SingleScan

/-! Transfer the two caps for 22 to the fullest bin. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (cap22)
open Sites (Board)
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}
  {b : Board w} {T U V : Finset ℤ}

theorem final_bound22 (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) (many : 14 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 22 →
      ((finalGroup U V).card:ℤ) ≤ cap22 V.card U.card 0 := by
  obtain ⟨f,h⟩ := (final_setup t a g d).cap22 many
  refine ⟨f,fun low => ?_⟩
  obtain ⟨i,j,k⟩ := h low
  have eq := Finset.card_sdiff_add_card_eq_card (show finalGroup U V ⊆ U from Finset.filter_subset _ _)
  unfold cap22
  split_ifs at * <;> omega

theorem bin_cap22 (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B)
    (l : A ⊆ D) (r : B ⊆ D) (many : 14 ≤ (mids rev B).card) :
    ∃ f : Fold w, paid f (Sites.board rev D).sites < 22 →
      (outX rev A B u:ℤ) ≤ cap22 (B.card-units B) (isolated A B).card (lost A B) := by
  let b := Sites.board rev D
  have t := tight_sites s d rev
  obtain ⟨a,g⟩ := groups l r rev
  have j := t.roll_card b.pos a.1 (u-1)
  obtain ⟨f,k⟩ := final_bound22 (b := b) (t.rolled (u-1) b.even)
    (a.rolled (u-1)) (g.rolled (u-1)) (disjoint_roll s d rev (u-1)) (j.symm ▸ many)
  refine ⟨f,fun low => ?_⟩
  have cap := k low
  have z := bin_lower s d h
  dsimp only at z
  change (↑(finalGroup ((free rev A B).image (roll (Sites.period w) (u-1)))
    ((mids rev B).image (roll (Sites.period w) (u-1)))).card:ℤ) ≤ cap22 (↑((mids rev B).image (roll (Sites.period w) (u-1))).card)
    (↑((free rev A B).image (roll (Sites.period w) (u-1))).card) 0 at cap
  rw [j,t.roll_card b.pos g.1] at cap
  have := free_total rev A B
  have := mid_count rev B
  unfold cap22 at cap ⊢
  split_ifs at * <;> omega

variable {z z' : ℤ}

def ShortRanksDemand (rev : Bool) (A B : Finset (Idx w)) (z : ℤ) : Prop :=
  z < 22 → 14 ≤ (B.card:ℤ)-units B →
    ∀ u ∈ armB rev B, (outX rev A B u:ℤ) ≤ cap22 (B.card-units B) (isolated A B).card (lost A B)

theorem ShortRanksDemand.raise (h : ShortRanksDemand rev A B z) (le : z ≤ z') :
    ShortRanksDemand rev A B z' := fun low => h (le.trans_lt low)

theorem short_rank_demand (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, ShortRanksDemand rev (arms w c).1 (arms w c).2 (score c f) := by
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
  by_cases many : 14 ≤ (B.card:ℤ)-units B
  case neg => exact ⟨line w,fun _ h => (many h).elim⟩
  have mc : 14 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap22 s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  refine ⟨Drawing.restoreWalk rev f,?_⟩
  change ShortRanksDemand rev A B _
  intro hi _
  unfold score at hi
  rw [Drawing.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 22
    omega))

def ShortRanksPrices (A B : Finset (Idx w)) (z : ℤ) := ∀ rev, ShortRanksDemand rev A B z

theorem short_rank_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, ShortRanksPrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := short_rank_demand w c false
  obtain ⟨g,b⟩ := short_rank_demand w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
