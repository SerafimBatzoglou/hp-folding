module

public import SquareFold.SlotSites
public import SquareFold.SlotFour
public import SquareFold.SlotScan

/-! Put the specified bin in the final group and count every
isolated center, including any extra centers in that group. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units Middle
open Sites (Board)
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}
  {b : Board w} {T U V : Finset ℤ}

def finalGroup (U V : Finset ℤ) := U.filter fun x => ∀ y ∈ V, y < x

theorem final_setup (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) :
    Window.Setup b T (U \ finalGroup U V) V (finalGroup U V) := by
  refine ⟨t,g.restrict Finset.sdiff_subset,a,g.restrict (Finset.filter_subset _ _),
    d.mono_left Finset.sdiff_subset,?_,fun _ p _ m => (Finset.mem_filter.mp m).2 _ p⟩
  intro x p y q
  obtain ⟨h,k⟩ := Finset.mem_sdiff.mp p
  by_contra! l
  exact k (Finset.mem_filter.mpr ⟨h,fun z m => ((Finset.mem_filter.mp q).2 z m).trans_le l⟩)

theorem final_bound (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) (many : 21 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 41 →
      ((finalGroup U V).card:ℤ) ≤ slotCap V.card U.card 0 := by
  obtain ⟨f,h⟩ := (final_setup t a g d).cap many
  refine ⟨f,fun low => ?_⟩
  obtain ⟨i,j,k⟩ := h low
  have eq := Finset.card_sdiff_add_card_eq_card (show finalGroup U V ⊆ U from Finset.filter_subset _ _)
  unfold slotCap
  split_ifs <;> omega

theorem bin_lower (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B) :
    let cut := roll (Sites.period w) (u-1)
    (outX rev A B u:ℤ) ≤
      (finalGroup ((free rev A B).image cut) ((mids rev B).image cut)).card + lost A B := by
  intro cut
  let P := partX rev A B u
  let Z := X rev (centers A ∩ P)
  have sub : P ⊆ isolated A B := Finset.filter_subset _ _
  have old : Z ⊆ free rev A B := Finset.image_mono _ (Finset.inter_subset_inter (Finset.Subset.refl _) sub)
  have keep : Z ⊆ X rev P := Finset.image_mono _ Finset.inter_subset_right
  have m : Z.image cut ⊆ finalGroup ((free rev A B).image cut) ((mids rev B).image cut) := by
    intro x p
    obtain ⟨z,l,rfl⟩ := Finset.mem_image.mp p
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (old l),?_⟩
    intro y q
    obtain ⟨v,j,rfl⟩ := Finset.mem_image.mp q
    exact before_bin d h (keep l) j
  have r := Finset.card_le_card m
  have eq := (tight_sites s d rev).roll_card (Sites.board rev A).pos
    (old.trans Finset.subset_union_left) (u-1)
  change (Z.image cut).card = Z.card at eq
  unfold Z at eq
  rw [X_card] at eq
  have rem : P \ centers A ⊆ isolated A B \ centers A :=
    fun _ j => Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp j).1,(Finset.mem_sdiff.mp j).2⟩
  have := Finset.card_le_card rem
  have := Finset.card_sdiff_add_card_inter P (centers A)
  change (P.card:ℤ) ≤ _
  rw [Finset.inter_comm P] at this
  unfold lost Z at *
  omega

theorem bin_cap (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B)
    (l : A ⊆ D) (r : B ⊆ D) (many : 21 ≤ (mids rev B).card) :
    ∃ f : Fold w, paid f (Sites.board rev D).sites < 41 →
      (outX rev A B u:ℤ) ≤ slotCap (B.card-units B) (isolated A B).card (lost A B) := by
  let b := Sites.board rev D
  have t := tight_sites s d rev
  obtain ⟨a,g⟩ := groups l r rev
  have j := t.roll_card b.pos a.1 (u-1)
  obtain ⟨f,k⟩ := final_bound (b := b) (t.rolled (u-1) b.even)
    (a.rolled (u-1)) (g.rolled (u-1)) (disjoint_roll s d rev (u-1)) (j.symm ▸ many)
  refine ⟨f,fun low => ?_⟩
  have cap := k low
  have z := bin_lower s d h
  dsimp only at z
  change (↑(finalGroup ((free rev A B).image (roll (Sites.period w) (u-1)))
    ((mids rev B).image (roll (Sites.period w) (u-1)))).card:ℤ) ≤ slotCap (↑((mids rev B).image (roll (Sites.period w) (u-1))).card)
    (↑((free rev A B).image (roll (Sites.period w) (u-1))).card) 0 at cap
  rw [j,t.roll_card b.pos g.1] at cap
  have := free_total rev A B
  have := mid_count rev B
  unfold slotCap at cap ⊢
  split_ifs at * <;> omega

end SquareFold.Swing
