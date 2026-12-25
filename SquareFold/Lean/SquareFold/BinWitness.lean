module

public import SquareFold.BinPair

/-! Only a pair maximizing the sum is needed in each reading.
After projecting to lengths, keep a pairwise list inequality,
so two different labels of the same size still constrain the test. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

theorem joined_fold (w : Word) (c : ℕ) (rev : Bool) (u v : ℤ) :
    let A := (arms w c).1
    let B := (arms w c).2
    u < v → u+1 ∈ armB rev B → v+1 ∈ armB rev B →
    ∃ f : Fold w, ∀ W : ℤ, score c f < W → W ≤ 2*((B.card:ℤ)-units B) →
      (outX rev A B (u+1):ℤ)+outX rev A B (v+1) ≤
        lost A B+allowance W (B.card-units B) := by
  intro A B uv left right
  have d : Disjoint A B := arms_disjoint w c
  have s : Alignment.Sides A B := Alignment.arm_sides w c
  have un : A ∪ B = selected w c := by
    unfold A B arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  obtain ⟨a,g⟩ := groups (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) rev
  obtain ⟨f,h⟩ := two_blocks (b := Sites.board rev (selected w c))
    (tight_sites s d rev) a
    (g.restrict (picked_sub (u := u+1) (v := v+1))) u v (by
      intro x hx y hy
      obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
      obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
      obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
      obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
      exact picked_order d uv left right j i (iff_of_true q p)) (by
      intro x hx y hy
      obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
      obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
      obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
      obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
      exact picked_order d uv left right j i (iff_of_false q p))
  refine ⟨Drawing.restoreWalk rev f,?_⟩
  intro W low many
  unfold score at low
  rw [Drawing.restore_paid] at low
  have eq : (B.card:ℤ)-units B = (mids rev B).card := by have := mid_count rev B; omega
  rw [eq] at many ⊢
  have := h W (by change (paid f (Drawing.readSites rev (selected w c)):ℤ) < W; omega) many
  have h' := picked_size rev A B (show u+1 ≠ v+1 by omega)
  omega


def PairDemand (rev : Bool) (A B : Finset (Idx w)) (z : ℤ) :=
  ∀ W : ℤ, z < W → W ≤ 2*((B.card:ℤ)-units B) →
    (lengthsX rev A B).Pairwise fun (i j : ℕ) =>
      (i:ℤ)+j ≤ lost A B+allowance W (B.card-units B)

theorem PairDemand.raise (p : PairDemand rev A B z) (le : z ≤ z') :
    PairDemand rev A B z' := fun W low => p W (le.trans_lt low)

theorem pair_demand (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, PairDemand rev (arms w c).1 (arms w c).2 (score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  let K := armB rev B
  let D := (K ×ˢ K).filter (fun p => p.1 < p.2)
  let val := fun p : ℤ × ℤ => (outX rev A B p.1:ℤ)+outX rev A B p.2
  have somePair : ∃ f : Fold w, ∀ W : ℤ, score c f < W → W ≤ 2*((B.card:ℤ)-units B) →
      ∀ p ∈ D, val p ≤ lost A B+allowance W (B.card-units B) := by
    by_cases ne : D.Nonempty
    case neg => exact ⟨line w,fun _ _ _ p m => (ne ⟨p,m⟩).elim⟩
    obtain ⟨⟨u,v⟩,m,mx⟩ := Finset.exists_max_image _ val ne
    obtain ⟨t,h⟩ := Finset.mem_filter.mp m
    obtain ⟨l,r⟩ := Finset.mem_product.mp t
    change u < v at h
    obtain ⟨f,a⟩ := joined_fold w c rev (u-1) (v-1) (by omega)
      (by rw [sub_add_cancel]; exact l) (by rw [sub_add_cancel]; exact r)
    rw [sub_add_cancel,sub_add_cancel] at a
    exact ⟨f,fun W low big p i => (mx p i).trans (a W low big)⟩
  obtain ⟨f,h⟩ := somePair
  refine ⟨f,fun W low big => ?_⟩
  rw [lengthsX,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro u i v j n
  rw [Finset.mem_sort] at i j
  have l := (Finset.mem_filter.mp i).1
  have r := (Finset.mem_filter.mp j).1
  rcases lt_or_gt_of_ne n with x|x
  · exact h W low big (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨l,r⟩,x⟩)
  rw [add_comm]
  exact h W low big (v,u) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨r,l⟩,x⟩)

def PairPrices (A B : Finset (Idx w)) (z : ℤ) := ∀ rev, PairDemand rev A B z

theorem pair_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, PairPrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := pair_demand w c false
  obtain ⟨g,b⟩ := pair_demand w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
