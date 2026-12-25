module

public import SquareFold.SlotTail
public import SquareFold.ReturnFour
public import SquareFold.ReturnScan

/-! Transfer the two caps for 34 to the fullest bin. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units Middle
open Sites (Board)
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}
  {b : Board w} {T U V : Finset ℤ}

theorem final_bound34 (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) (many : 22 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 34 →
      ((finalGroup U V).card:ℤ) ≤ cap34 V.card U.card 0 := by
  obtain ⟨f,h⟩ := (final_setup t a g d).cap34 many
  refine ⟨f,fun low => ?_⟩
  obtain ⟨i,j,k⟩ := h low
  have eq := Finset.card_sdiff_add_card_eq_card (show finalGroup U V ⊆ U from Finset.filter_subset _ _)
  unfold cap34
  split_ifs at * <;> omega

theorem bin_cap34 (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B)
    (l : A ⊆ D) (r : B ⊆ D) (many : 22 ≤ (mids rev B).card) :
    ∃ f : Fold w, paid f (Sites.board rev D).sites < 34 →
      (outX rev A B u:ℤ) ≤ cap34 (B.card-units B) (isolated A B).card (lost A B) := by
  let b := Sites.board rev D
  have t := tight_sites s d rev
  obtain ⟨a,g⟩ := groups l r rev
  have j := t.roll_card b.pos a.1 (u-1)
  obtain ⟨f,k⟩ := final_bound34 (b := b) (t.rolled (u-1) b.even)
    (a.rolled (u-1)) (g.rolled (u-1)) (disjoint_roll s d rev (u-1)) (j.symm ▸ many)
  refine ⟨f,fun low => ?_⟩
  have cap := k low
  have z := bin_lower s d h
  dsimp only at z
  change (↑(finalGroup ((free rev A B).image (roll (Sites.period w) (u-1)))
    ((mids rev B).image (roll (Sites.period w) (u-1)))).card:ℤ) ≤ cap34 (↑((mids rev B).image (roll (Sites.period w) (u-1))).card)
    (↑((free rev A B).image (roll (Sites.period w) (u-1))).card) 0 at cap
  rw [j,t.roll_card b.pos g.1] at cap
  have := free_total rev A B
  have := mid_count rev B
  unfold cap34 at cap ⊢
  split_ifs at * <;> omega

end SquareFold.Swing
