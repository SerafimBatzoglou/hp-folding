module

public import SquareFold.FinalTables
public import SquareFold.FinalOne
public import SquareFold.FinalScan

/-! An individual cap from a single lock, alongside a two-group
cap from the full grid. Both pay the same loss of centers. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs Large Middle
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u W : ℤ} {a n k L : ℕ}

theorem one_peak (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L)
    (cell : Cell n a k L 0 0) (h : u ∈ armB rev B) : (oneBin rev A B u).card ≤ L := by
  by_contra! bad
  obtain ⟨G,g,size⟩ := Finset.exists_subset_card_eq bad
  have sub : G ⊆ X rev (centers A) := g.trans (Finset.image_mono _ Finset.inter_subset_left)
  have num := e.centers
  have more := e.space
  have pos := e.pos
  obtain ⟨U,keep,c,ns⟩ := Finset.exists_subsuperset_card_eq sub (show G.card ≤ a by omega)
    (show a ≤ (X rev (centers A)).card by rw [X_card,center_card]; exact num)
  obtain ⟨V,b,nt,small⟩ := prefer e.tokens rev
  have hp : 4 ≤ Sites.period w := by unfold Sites.period; omega
  obtain ⟨x,p⟩ := listing (U := U) (fun _ i _ j => tight_centers s rev _ (c i) _ (c j)) hp (by omega)
  obtain ⟨v,q⟩ := listing (U := V) (fun _ i _ j => tight_tokens s rev _ (b i) _ (b j)) hp (by omega)
  let R := listed s l r c b p q
  have charge : 2*W+((V ∩ singles rev B).card:ℤ) ≤ 4*(k:ℤ) := by
    have := e.charge
    have := mid_count rev B
    omega
  obtain ⟨i,hi,m⟩ := place s d l r c b p q h g keep
  have bound := m.card keep p
  have peak' : L+1 ≤ peak (R.offset i).X (R.offset i).Y 0 := by
    change L+1 ≤ R.X (i+1)-R.Y (i+0)
    rw [Nat.add_zero]
    exact le_trans size.ge bound
  have t := lock (R.offset i).wheel (by omega : 0 < V.card) (by omega : 0 < L+1) peak'
  have f : Cell V.card U.card k L 0 0 := by rw [nt,ns]; exact cell
  exact f (R.offset i).wheel ((R.offset i).no_routes low e.short charge) t t

theorem solo_limit (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L)
    (cell : Cell n a k L 0 0) (loss : lost A B ≤ u) :
    ∀ j ∈ lengthsX rev A B, (j:ℤ) ≤ L+u := by
  intro j i
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp i
  rw [Finset.mem_sort] at m
  have := one_peak s d l r low e cell (Finset.mem_filter.mp m).1
  have := bin_loss rev A B z
  omega

theorem combined_limit (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L)
    (grid : Grid n a k L) (loss : lost A B ≤ u) :
    PairLimit (lengthsX rev A B) (L+u) ∧
    ∀ j ∈ lengthsX rev A B, (j:ℤ) ≤ L+u := by
  have cap := pair_bound s d l r low e (grid.ceiling e.pos)
  refine ⟨List.Pairwise.imp (fun h => ?_) cap,?_⟩
  · omega
  exact solo_limit s d l r low e (grid 0 e.pos 0 (Nat.zero_le _)) loss

end SquareFold.Mixed
