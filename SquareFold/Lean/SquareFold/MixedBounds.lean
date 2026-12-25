module

public import SquareFold.MixedPeaks
public import SquareFold.ClosePairBins

/-! A numerical ceiling applies to every larger physical inventory.
When thinning, prefer doubles and retain the designated free centers. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Large
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u z W : ℤ}
    {a n k L : ℕ}

theorem prefer (r : n ≤ units B) (rev : Bool) :
    ∃ V ⊆ tokens rev B, V.card = n ∧ (V ∩ singles rev B).card ≤ n-(mids rev B).card := by
  have le : min n (mids rev B).card ≤ (mids rev B).card := min_le_right _ _
  obtain ⟨R,s,t⟩ := Finset.exists_subset_card_eq le
  obtain ⟨V,h,m,c⟩ := Finset.exists_subsuperset_card_eq
    (show R ⊆ tokens rev B from s.trans Finset.subset_union_left)
    (show R.card ≤ n by omega) (r.trans_eq (token_count rev B).1.symm)
  have d : Disjoint R (V ∩ singles rev B) :=
    (separate_types rev B).mono s Finset.inter_subset_right
  have q := Finset.card_le_card (Finset.union_subset h (Finset.inter_subset_left (s₂ := singles rev B)))
  rw [Finset.card_union_of_disjoint d] at q
  exact ⟨V,m,c,by omega⟩

structure Enough (A B : Finset (Idx w)) (W : ℤ) (n a k L : ℕ) : Prop where
  centers : a ≤ units A
  tokens : n ≤ units B
  pos : 0 < n
  space : L < a
  short : k ≤ 16
  charge : 2*W + (n-(B.card-units B):ℕ) ≤ 4*(k:ℤ)

theorem two_bins (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L) (cap : Ceiling n a k L)
    (h : u ∈ armB rev B) (t : z ∈ armB rev B) :
    (oneBin rev A B u ∪ oneBin rev A B z).card ≤ L := by
  by_contra! bad
  obtain ⟨G,g,size⟩ := Finset.exists_subset_card_eq bad
  have sub : G ⊆ X rev (centers A) := g.trans (Finset.union_subset
    (Finset.image_mono _ Finset.inter_subset_left) (Finset.image_mono _ Finset.inter_subset_left))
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
  let left := G ∩ oneBin rev A B u
  let right := G ∩ oneBin rev A B z
  have gl : left ⊆ U := Finset.inter_subset_left.trans keep
  have gr : right ⊆ U := Finset.inter_subset_left.trans keep
  obtain ⟨i,hi,pl⟩ := place s d l r c b p q h Finset.inter_subset_right gl
  obtain ⟨j,hj,pr⟩ := place s d l r c b p q t Finset.inter_subset_right gr
  have eq : left ∪ right = G := by
    rw [show left ∪ right = G ∩ (oneBin rev A B u ∪ oneBin rev A B z) from
      (Finset.inter_union_distrib_left _ _ _).symm,Finset.inter_eq_left.mpr g]
  obtain ⟨single,both⟩ := R.two low e.short charge (L := L) (by rw [nt,ns]; exact cap) hi hj
  by_cases same : i = j
  · subst j
    have bound := ((pl.union pr).card (Finset.union_subset gl gr) p).trans single
    rw [eq] at bound
    omega
  have bound := (Finset.card_union_le left right).trans
    ((Nat.add_le_add (pl.card gl p) (pr.card gr p)).trans (both same))
  rw [eq] at bound
  omega

theorem pair_bound (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L) (cap : Ceiling n a k L) :
    PairLimit (lengthsX rev A B) (lost A B+L) := by
  rw [PairLimit,lengthsX,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro x i y h ne
  rw [Finset.mem_sort] at i h
  have m := picked_size rev A B ne
  rw [picked,joined,Finset.inter_union_distrib_left,X,Finset.image_union] at m
  change (outX rev A B x:ℤ)+outX rev A B y ≤
    ((oneBin rev A B x ∪ oneBin rev A B y).card:ℤ)+lost A B at m
  have := two_bins s d l r low e cap (Finset.mem_filter.mp i).1 (Finset.mem_filter.mp h).1
  omega

end SquareFold.Mixed
