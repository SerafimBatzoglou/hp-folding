module

public import SquareFold.CutPrices
public import SquareFold.BlockWitness
public import SquareFold.BlockTrial
public import SquareFold.Retained
public import SquareFold.WeightTrial
public import SquareFold.BlockPrice
public import SquareFold.WeightPrice
public import SquareFold.SwingWitness

/-! Paid comparisons within the uniform crossing bound. -/
@[expose] public section

namespace SquareFold.Units
open SquareHP Cuts Middle
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {c : ℕ}

theorem block_witness_up (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2)
    (s : ArcSeparated rev A B) (free : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j) :
    ∃ f : Slim w, blockValue A B ≤ Slim.score c f := by
  let n := min (units A) (units B)
  obtain ⟨U,u,_,eu,ku⟩ := chooseA rev n (min_le_left _ _)
  obtain ⟨T,t,_,et,kt⟩ := chooseB rev n (min_le_right _ _)
  obtain ⟨f,e⟩ := Sites.subset_witness_up (w := w) (c := c) rev (u.trans l) (t.trans r)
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
  unfold Slim.score
  omega

end SquareFold.Units

namespace SquareFold.Units.Arc
open SquareHP Middle

variable {w : Word} {c : ℕ} {rev : Bool} {A : Finset (Idx w)}
    {s t R : Finset ℤ} {u : ℤ}

theorem Safe.trial_up (ok : Safe s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Slim w, ∀ W k : ℤ, Slim.score c f < W → blockTarget W k ≤ count s →
      2*(count t:ℤ)-t.card ≤ k+2 → Outside W k s.card (count s) t.card (count t) := by
  obtain ⟨A,a,rfl⟩ := indices l
  obtain ⟨B,b,rfl⟩ := indices r
  have no : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j := by
    intro i m j n edge
    have := ok.free _ (Finset.mem_image_of_mem _ m) _ (Finset.mem_image_of_mem _ n)
    have := signed_bond rev edge
    omega
  obtain ⟨f,earned⟩ := block_witness_up a b (rev := rev) ok.ordered no
  refine ⟨f,?_⟩
  simp only [X_card,X_count]
  intro W k low large few
  exact outside_of_score large few (earned.trans_lt low)

theorem Gap.trial_up (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Slim w, ∀ W : ℤ, Slim.score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*blockTarget W (2*(count t:ℤ)-t.card) ≤ count s →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s)+1 := by
  have pos : 0 < (heads s).card := Finset.card_pos.mpr ⟨_,g.head⟩
  obtain ⟨v,a,z⟩ := cut (heads s) (u+1) (n := (heads s).card/2) (by omega)
  obtain ⟨p,i,q,b,e⟩ := extremes ne v
  have n : v ∉ t := Finset.disjoint_left.mp d (head_mem a)
  obtain ⟨f,first⟩ := (g.early_safe h a i t).trial_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',second⟩ := (g.late_safe h a b n).trial_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨Slim.select c f f',?_⟩
  intro W low few size
  rw [Slim.select_score] at low
  have := early_units s u v
  have := late_units s u v
  rw [card_heads] at z
  have one := first W (2*(count t:ℤ)-t.card) (by omega) (by omega) (back_clip j n p)
  have two := second W (2*(count t:ℤ)-t.card) (by omega) (by omega) (front_clip j v q)
  have := both_sites s u v
  have := total_outside sub i e fun y hy => (g.space y hy v (head_mem a)).2.2
  have := two_blocks (r := (R.card:ℤ)+2) (L := t.card) one two few (by omega) (by omega)
  omega

end SquareFold.Units.Arc

namespace SquareFold.Units
open SquareHP Middle Large

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {u W v : ℤ}

theorem retain_price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, RetainPrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  let trial := fun i => bestRun (partX rev A B i) B (partX rev A B i).card
  by_cases ne : (armB rev B).Nonempty
  · obtain ⟨u,h,mx⟩ := Finset.exists_max_image _ trial ne
    let S := partX rev A B u
    have sub : S ⊆ A := partX_sub
    have eq : partX rev S B u = S := by
      ext i
      constructor
      · exact fun m => partX_sub m
      intro m
      have z := Finset.mem_filter.mp (show i ∈ partX rev A B u from m)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,(Finset.mem_filter.mp z.1).2⟩,z.2⟩
    obtain ⟨f,k⟩ := prefer_left_up (c := c) sub (Finset.Subset.refl B)
      ((arms_disjoint w c).mono_left sub) h
    change (bestRun S B (partX rev S B u).card:ℤ) ≤ _ at k
    rw [eq] at k
    exact ⟨f,fun i p => (Int.ofNat_le.mpr (mx i p)).trans k⟩
  exact ⟨Slim.blank w,fun _ m => (ne ⟨_,m⟩).elim⟩

end SquareFold.Units

namespace SquareFold.Units.Arc
open SquareHP Middle

variable {w : Word} {c : ℕ} {rev : Bool} {s t R : Finset ℤ} {u : ℤ}

theorem Safe.weight_limit_up (ok : Safe s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Slim w, ∀ W k : ℤ, Slim.score c f < W → 3*((s.card:ℤ)-count s) ≤ W →
      W+k+2 ≤ (count s:ℤ)+s.card →
      2*(count t:ℤ)-t.card ≤ k+2 → (t.card:ℤ)+(s.card-count s) ≤ W-1 := by
  obtain ⟨A,a,rfl⟩ := indices l
  obtain ⟨B,b,rfl⟩ := indices r
  have no : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j := by
    intro i m j n edge
    have := ok.free _ (Finset.mem_image_of_mem _ m) _ (Finset.mem_image_of_mem _ n)
    have := signed_bond rev edge
    omega
  obtain ⟨f,earned⟩ := block_witness_up a b (rev := rev) ok.ordered no
  refine ⟨f,?_⟩
  simp only [X_card,X_count]
  intro W k low few enough singles
  have bound := earned.trans_lt low
  unfold blockValue at bound
  dsimp only at bound
  have := limits A
  have := limits B
  omega

theorem Gap.weight_trial_up (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Slim w, ∀ W : ℤ, Slim.score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*(W+(2*(count t:ℤ)-t.card)+3) ≤ (count s:ℤ)+s.card →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s)+1 := by
  by_cases big : 4 ≤ count s + s.card
  case neg =>
    refine ⟨Slim.blank w,?_⟩
    intro W low _ size
    have := cover t
    unfold Slim.score at low
    omega
  obtain ⟨v,a,lateBig,earlyBig⟩ := weighted_cut s u big
  obtain ⟨p,i,q,b,e⟩ := extremes ne v
  have n : v ∉ t := Finset.disjoint_left.mp d (head_mem a)
  obtain ⟨f,first⟩ := (g.early_safe h a i t).weight_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',second⟩ := (g.late_safe h a b n).weight_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨Slim.select c f f',?_⟩
  intro W low few size
  rw [Slim.select_score] at low
  have := early_units s u v
  have := late_units s u v
  have := both_sites s u v
  have := total_outside sub i e fun y hy => (g.space y hy v (head_mem a)).2.2
  have aa := pair_count (early s u v)
  have bb := pair_count (late s u v)
  have one := first W (2*(count t:ℤ)-t.card) (by omega) (by omega) (by omega) (back_clip j n p)
  have two := second W (2*(count t:ℤ)-t.card) (by omega) (by omega) (by omega) (front_clip j v q)
  omega

end SquareFold.Units.Arc

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

theorem block_price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, BlockPrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  by_cases ne : (armA rev A).Nonempty
  · obtain ⟨u,h,hi⟩ := Finset.exists_max_image _ (outY rev A B) ne
    have mx (r : ℕ) (mr : r ∈ lengthsY rev A B) : 0 < r ∧ r ≤ outY rev A B u := by
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
      rw [Finset.mem_sort] at m
      exact ⟨(Finset.mem_filter.mp m).2,hi _ (Finset.mem_filter.mp m).1⟩
    by_cases pos : 0 < outY rev A B u
    · have d : Disjoint A B := arms_disjoint w c
      have s : Disjoint (X rev A) (X rev B) := by
        rw [Finset.disjoint_left]
        intro x i j
        obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp i
        obtain ⟨v,n,e⟩ := Finset.mem_image.mp j
        exact Finset.disjoint_left.mp d m ((coord_inj rev e) ▸ n)
      obtain ⟨_,a,b⟩ := Alignment.arm_sides w c
      have p : (X rev (partY rev A B u)).Nonempty := by
        rw [← Finset.card_pos,X_card]
        exact pos
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).trial_up (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      simp only [X_card,X_count] at g
      exact ⟨f,fun W low few size r m =>
        (Int.ofNat_le.mpr (mx r m).2).trans (g W low few size)⟩
    refine ⟨Slim.blank w,fun _ _ _ _ r m => ?_⟩
    have := mx r m
    omega
  refine ⟨Slim.blank w,fun _ _ _ _ r mr => ?_⟩
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
  rw [Finset.mem_sort] at m
  exact (ne ⟨_,(Finset.mem_filter.mp m).1⟩).elim

theorem blocks_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, ∀ rev, BlockPrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := block_price_up w c false
  obtain ⟨g,b⟩ := block_price_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Units

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

theorem weight_price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, WeightPrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  by_cases ne : (armA rev A).Nonempty
  · obtain ⟨u,h,hi⟩ := Finset.exists_max_image _ (outY rev A B) ne
    have mx (r : ℕ) (mr : r ∈ lengthsY rev A B) : 0 < r ∧ r ≤ outY rev A B u := by
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
      rw [Finset.mem_sort] at m
      exact ⟨(Finset.mem_filter.mp m).2,hi _ (Finset.mem_filter.mp m).1⟩
    by_cases pos : 0 < outY rev A B u
    · have d : Disjoint A B := arms_disjoint w c
      have s : Disjoint (X rev A) (X rev B) := by
        rw [Finset.disjoint_left]
        intro x i j
        obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp i
        obtain ⟨v,n,e⟩ := Finset.mem_image.mp j
        exact Finset.disjoint_left.mp d m ((coord_inj rev e) ▸ n)
      obtain ⟨_,a,b⟩ := Alignment.arm_sides w c
      have p : (X rev (partY rev A B u)).Nonempty := by
        rw [← Finset.card_pos,X_card]
        exact pos
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).weight_trial_up (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      simp only [X_card,X_count] at g
      exact ⟨f,fun W low few size r m =>
        (Int.ofNat_le.mpr (mx r m).2).trans (g W low few size)⟩
    refine ⟨Slim.blank w,fun _ _ _ _ r m => ?_⟩
    have := mx r m
    omega
  refine ⟨Slim.blank w,fun _ _ _ _ r mr => ?_⟩
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
  rw [Finset.mem_sort] at m
  exact (ne ⟨_,(Finset.mem_filter.mp m).1⟩).elim

theorem mass_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, MassPrice (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨a,i⟩ := retain_price_up w c false
  obtain ⟨b,j⟩ := retain_price_up w c true
  obtain ⟨d,k⟩ := weight_price_up w c false
  obtain ⟨e,l⟩ := weight_price_up w c true
  refine ⟨Slim.select c (Slim.select c a b) (Slim.select c d e),?_⟩
  rw [Slim.select_score,Slim.select_score,Slim.select_score]
  intro rev
  cases rev
  · exact ⟨i.raise (by omega),k.raise (by omega)⟩
  exact ⟨j.raise (by omega),l.raise (by omega)⟩

end SquareFold.Units

namespace SquareFold.Swing
open SquareHP SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool}

theorem price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, Price rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
  case neg => exact ⟨Slim.blank w,fun h => (two h).elim⟩
  obtain ⟨u,v,uv,labels⟩ := two_labels two
  obtain ⟨a,g⟩ := groups (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) rev
  obtain ⟨f,h⟩ := two_blocks_up (b := Sites.board rev (selected w c))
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
  refine ⟨Slim.restore rev f,?_⟩
  change Price rev A B _
  intro _ W low many
  unfold Slim.score at low
  rw [Slim.restore_paid] at low
  have eq : (B.card:ℤ)-units B = (mids rev B).card := by have := mid_count rev B; omega
  rw [eq] at many ⊢
  have := h W (by change (paid f (Drawing.readSites rev (selected w c)):ℤ) < W; omega) many
  have := enough rev A B
  omega

theorem witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, Prices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := price_up w c false
  obtain ⟨g,b⟩ := price_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
