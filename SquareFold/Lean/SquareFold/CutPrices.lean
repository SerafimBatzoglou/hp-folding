module

public import SquareFold.CutLists
public import SquareFold.GapRuns
public import SquareFold.RunPriority
public import SquareFold.PriorityPeaks
public import SquareFold.SwingBound
public import SquareFold.SwingCut
public import SquareFold.ArcDrawing
public import SquareFold.FreeBill
public import SquareFold.PriorLocations
public import SquareFold.PriorFilter
public import SquareFold.PriorWinner
public import SquareFold.FreeSearch

/-! Paid comparisons within the uniform crossing bound. -/
@[expose] public section

namespace SquareFold.Units
open SquareHP Cuts
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v x y : ℤ}

theorem peak_witness_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, Peaks rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  have d : Disjoint A B := arms_disjoint w c
  have left : ∃ f : Slim w, ∀ y ∈ armB rev B,
      min (outX rev A B y:ℤ) (B.card:ℤ) ≤ Slim.score c f := by
    by_cases ne : (armB rev B).Nonempty
    · obtain ⟨y,m,h⟩ := Finset.exists_max_image _ (outX rev A B) ne
      obtain ⟨f,e⟩ := Sites.subset_witness_up (w := w) (c := c) rev
        (partX_sub (rev := rev) (B := B) (y := y)) (Finset.Subset.refl B)
      have b := left_gap d m (by unfold Slim.score; omega) (e false)
      exact ⟨f,fun z hz => (min_le_min (Int.ofNat_le.mpr (h z hz)) le_rfl).trans b⟩
    exact ⟨Slim.blank w,fun _ i => (ne ⟨_,i⟩).elim⟩
  have right : ∃ f : Slim w, ∀ x ∈ armA rev A,
      min (A.card:ℤ) (outY rev A B x:ℤ) ≤ Slim.score c f := by
    by_cases ne : (armA rev A).Nonempty
    · obtain ⟨x,m,h⟩ := Finset.exists_max_image _ (outY rev A B) ne
      obtain ⟨f,e⟩ := Sites.subset_witness_up (w := w) (c := c) rev (Finset.Subset.refl A)
        (partY_sub (rev := rev) (A := A) (x := x))
      have b := right_gap d m (e false)
      exact ⟨f,fun z hz => (min_le_min le_rfl (Int.ofNat_le.mpr (h z hz))).trans b⟩
    exact ⟨Slim.blank w,fun _ i => (ne ⟨_,i⟩).elim⟩
  obtain ⟨f,l⟩ := left
  obtain ⟨g,r⟩ := right
  refine ⟨Slim.select c f g,?_⟩
  rw [Slim.select_score]
  exact ⟨fun _ m => le_max_of_le_left (l _ m),fun _ m => le_max_of_le_right (r _ m)⟩

end SquareFold.Units

namespace SquareFold.Units
open SquareHP Cuts

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {c : ℕ} {x y : ℤ}

theorem prefer_left_up (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2)
    (d : Disjoint A B) (m : y ∈ armB rev B) :
    ∃ f : Slim w, (bestRun A B (outX rev A B y):ℤ) ≤ Slim.score c f := by
  let S := partX rev A B y
  have sub : S ⊆ A := partX_sub
  change ∃ f : Slim w, (bestRun A B S.card:ℤ) ≤ Slim.score c f
  let n := min (units S) (units B)
  obtain ⟨U,u,i,eu,ku⟩ := chooseA rev n (min_le_left _ _)
  obtain ⟨T,t,j,et,kt⟩ := chooseB rev n (min_le_right _ _)
  obtain ⟨f,e⟩ := Sites.subset_witness_up (w := w) (c := c) rev ((u.trans sub).trans l) (t.trans r)
  refine ⟨f,bestRun_bound sub ?_⟩
  change (n:ℤ) + _ + _ ≤ Slim.score c f
  by_cases ne : (armA rev U).Nonempty
  · have ds : Disjoint U B := d.mono_left (u.trans sub)
    have sep : Split (armA rev U) (armB rev T) := by
      apply split_left_sub ne j (apart_arms _ _ _ ds) (reflected.mp m)
      intro a ha
      obtain ⟨p,h,z⟩ := Finset.mem_image.mp (head_mem ha)
      have o := (Finset.mem_filter.mp (u h)).2
      unfold ownerX at o
      rw [← z]
      omega
    have free : edges U T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      obtain ⟨c,g⟩ := Finset.mem_product.mp a
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (u c)).1).2 ⟨_,t g,b⟩
    have := full_price (ds.mono_right t) sep free (e false) (eu.trans et.symm)
    omega
  rw [← Finset.card_pos,cardA] at ne
  unfold Slim.score
  omega

theorem prefer_right_up (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2)
    (d : Disjoint A B) (m : x ∈ armA rev A) :
    ∃ f : Slim w, (bestRun B A (outY rev A B x):ℤ) ≤ Slim.score c f := by
  let S := partY rev A B x
  have sub : S ⊆ B := partY_sub
  change ∃ f : Slim w, (bestRun B A S.card:ℤ) ≤ Slim.score c f
  let n := min (units S) (units A)
  obtain ⟨U,u,i,eu,ku⟩ := chooseA rev n (min_le_right _ _)
  obtain ⟨T,t,j,et,kt⟩ := chooseB rev n (min_le_left _ _)
  obtain ⟨f,e⟩ := Sites.subset_witness_up (w := w) (c := c) rev (u.trans l) ((t.trans sub).trans r)
  refine ⟨f,bestRun_bound sub ?_⟩
  change (n:ℤ) + _ + _ ≤ Slim.score c f
  by_cases ne : (armA rev U).Nonempty
  · have ds : Disjoint A T := d.mono_right (t.trans sub)
    have sep : Split (armA rev U) (armB rev T) := by
      apply split_right_sub ne i (apart_arms _ _ _ ds) m
      intro b hb
      have a := reflected.mp (head_mem (reflected.mp hb))
      rw [sub_sub_cancel] at a
      obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp a
      exact (Finset.mem_filter.mp (t h)).2
    have free : edges U T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      obtain ⟨c,g⟩ := Finset.mem_product.mp a
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (t g)).1).2 ⟨_,u c,b.symm⟩
    have := full_price (ds.mono_left u) sep free (e false) (eu.trans et.symm)
    omega
  rw [← Finset.card_pos,cardA] at ne
  unfold Slim.score
  omega

end SquareFold.Units

namespace SquareFold.Units
open SquareHP

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v : ℤ}

theorem priority_witness_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, Priority rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  have d : Disjoint A B := arms_disjoint w c
  have left : ∃ f : Slim w, ∀ y ∈ armB rev B,
      (bestRun A B (outX rev A B y):ℤ) ≤ Slim.score c f := by
    by_cases ne : (armB rev B).Nonempty
    · obtain ⟨y,m,h⟩ := Finset.exists_max_image _ (outX rev A B) ne
      obtain ⟨f,b⟩ := prefer_left_up (c := c) (Finset.Subset.refl _) (Finset.Subset.refl _) d m
      exact ⟨f,fun z hz => (Int.ofNat_le.mpr (bestRun_mono _ _ (h z hz))).trans b⟩
    exact ⟨Slim.blank w,fun _ i => (ne ⟨_,i⟩).elim⟩
  have right : ∃ f : Slim w, ∀ x ∈ armA rev A,
      (bestRun B A (outY rev A B x):ℤ) ≤ Slim.score c f := by
    by_cases ne : (armA rev A).Nonempty
    · obtain ⟨x,m,h⟩ := Finset.exists_max_image _ (outY rev A B) ne
      obtain ⟨f,b⟩ := prefer_right_up (c := c) (Finset.Subset.refl _) (Finset.Subset.refl _) d m
      exact ⟨f,fun z hz => (Int.ofNat_le.mpr (bestRun_mono _ _ (h z hz))).trans b⟩
    exact ⟨Slim.blank w,fun _ i => (ne ⟨_,i⟩).elim⟩
  obtain ⟨f,l⟩ := left
  obtain ⟨g,r⟩ := right
  refine ⟨Slim.select c f g,?_⟩
  rw [Slim.select_score]
  exact ⟨fun _ m => le_max_of_le_left (l _ m),fun _ m => le_max_of_le_right (r _ m)⟩

end SquareFold.Units

namespace SquareFold.Swing
open SquareHP
open Sites (Board)

variable {w : Word} {b : Board w} {i : Bool} {T A B C D : Finset ℤ}

theorem Four.pair_bound_up (h : Four b i T A B C D) :
    ∃ f : Slim w, ∀ W : ℤ, paid f b.sites < W → W ≤ 2*((A.card:ℤ)+C.card) →
      (B.card:ℤ)+D.card ≤ allowance W (A.card+C.card) := by
  classical
  obtain ⟨f₀,a⟩ := h.single_up
  obtain ⟨f₁,d⟩ := h.rotate.single_up
  obtain ⟨f₂,c⟩ := h.rotate.rotate.single_up
  obtain ⟨f₃,e⟩ := h.rotate.rotate.rotate.single_up
  obtain ⟨f₄,one⟩ := h.mixed_up
  obtain ⟨f₅,two⟩ := h.rotate.mixed_up
  simp only [shift_card] at d c e two
  simp only [Nat.cast_min] at one two
  let F : Finset (Slim w) := {f₀,f₁,f₂,f₃,f₄,f₅}
  obtain ⟨f,_,best⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun W low large => ?_⟩
  have top (g : Slim w) (m : g ∈ F) : (paid g b.sites:ℤ) < W :=
    lt_of_le_of_lt (Int.ofNat_le.mpr (best g m)) low
  exact both_bounds large (a.trans_lt (top _ (by simp [F]))) (c.trans_lt (top _ (by simp [F])))
    (d.trans_lt (top _ (by simp [F]))) (e.trans_lt (top _ (by simp [F])))
    (one.trans_lt (top _ (by simp [F]))) (two.trans_lt (top _ (by simp [F])))

end SquareFold.Swing

namespace SquareFold.Swing
open SquareHP
open Sites (Board)

variable {w : Word} {b : Board w} {n u v x y : ℤ} {T U V : Finset ℤ} {i : Bool}

theorem two_blocks_up (t : Tight b.n T) (a : Group b T false V) (c : Group b T true U)
    (u v : ℤ)
    (f : Before (front (V.image (roll b.n u)) v) (front (U.image (roll b.n u)) v))
    (g : Before (back (V.image (roll b.n u)) v) (back (U.image (roll b.n u)) v)) :
    ∃ z : Slim w, ∀ W : ℤ, paid z b.sites < W → W ≤ 2*(V.card:ℤ) →
      (U.card:ℤ) ≤ allowance W V.card := by
  let X := U.image (roll b.n u)
  let Y := V.image (roll b.n u)
  have h : Four b false (T.image (roll b.n u)) (front Y v) (front X v) (back Y v) (back X v) :=
    ⟨t.rolled u b.even,(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),f,split_at _ _ _,split_at _ _ _,
     split_at _ _ _,split_at _ _ _,g⟩
  have z := h.pair_bound_up
  rw [← Nat.cast_add,← Nat.cast_add,split_card,split_card] at z
  unfold X Y at z
  rw [t.roll_card b.pos a.1,t.roll_card b.pos c.1] at z
  exact z

end SquareFold.Swing

namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {i : Bool} {U V T A B C D : Finset ℤ}
  {a c d e u : ℤ}

theorem limited_witness_up (b : Board w) (top : ℕ) :
    ∃ f : Slim w, paid f b.sites < 2*(top+1) → Limited b top := by
  by_cases ok : Limited b top
  · exact ⟨Slim.blank w,fun _ => ok⟩
  unfold Limited at ok
  push Not at ok
  obtain ⟨_,_,_,_,_,_,h,bad⟩ := ok
  obtain ⟨f,price⟩ := h.mixed_up
  exact ⟨f,fun _ => by omega⟩

theorem short_witness_up (b : Board w) :
    ∃ f : Slim w, paid f b.sites < 27 → Short b := by
  obtain ⟨f,k⟩ := limited_witness_up b 13
  exact ⟨f,fun m => k (by omega)⟩

end SquareFold.Swing.Arcs

namespace SquareFold.Units
open SquareHP Large Cuts

variable {w : Word} {s t : Finset (Idx w)} {v : ℤ} {rev : Bool}

theorem reading_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, ReadBoth (arms w c).1 (arms w c).2 (Slim.score c f) := by
  have p (r : Bool) := Sites.subset_witness_up (w := w) (c := c) r
    (Finset.Subset.refl _) (Finset.Subset.refl _)
  obtain ⟨f,e⟩ := p false
  obtain ⟨g,h⟩ := p true
  refine ⟨Slim.select c f g,?_⟩
  intro r m
  rw [Slim.select_score]
  cases r
  · exact (e m).raise (le_max_left _ _)
  exact (h m).raise (le_max_right _ _)

end SquareFold.Units

namespace SquareFold.Prior
open SquareHP Alignment Alignment.Match SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {u : Bool} {k : ℕ} {m : Offer}

theorem per_shift_up (s : Sides A B)
    (a : onCircle (Follows (Sites.period w) (rule d h)) (plan d h u k))
    (l : oneTurn left (plan d h u k)) (r : oneTurn right (plan d h u k)) :
    ∃ f : Slim w, tally (plan d h u k) (net (rule d h)) ≤ 2*(2*(paid f (A ∪ B):ℤ)+1) :=
  physical_circle_up s (fun _ i => plan_physical i) a l r

end SquareFold.Prior

namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {g : Gains} {α : Type} {f : α → Option Offer} {L : List α}

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)
  (u : Bool) (k : ℕ)

theorem shift_witness_up (s : Sides A B) :
    ∃ f : Slim w, tally (plan d h u k) (net (rule d h)) ≤ 2*(2*(paid f (A ∪ B):ℤ)+1) := by
  obtain ⟨l,r⟩ := physical_turns s d h u k
  exact per_shift_up s (follows_circle d h u k s) l r

end SquareFold.Prior

namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

theorem best_fold_up (s : Sides A B) :
    ∃ f : Slim w, value d h (best d h) ≤ 2*(2*(paid f (A ∪ B):ℤ)+1) :=
  shift_witness_up d h _ _ s

theorem single_winner_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, ∀ h : units (arms w c).2 < units (arms w c).1,
      value (arms_disjoint w c) h (best (arms_disjoint w c) h) ≤
        2*(2*(paid f (selected w c):ℤ)+1) := by
  by_cases h : units (arms w c).2 < units (arms w c).1
  · obtain ⟨f,l⟩ := best_fold_up (arms_disjoint w c) h (arm_sides w c)
    have eq : (arms w c).1 ∪ (arms w c).2 = selected w c := by
      unfold arms selected
      dsimp only
      split
      · rfl
      exact Finset.union_comm _ _
    rw [eq] at l
    exact ⟨f,fun _ => l⟩
  exact ⟨Slim.blank w,fun p => (h p).elim⟩

end SquareFold.Prior

namespace SquareFold
open SquareHP SquareFold.Units

namespace Units
open Middle Large
variable {w : Word} {s t : Finset (Idx w)} {v u m W M : ℤ}

theorem complete_prices_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, CompletePrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,x⟩ := reading_witness_up w c
  obtain ⟨g,y⟩ := priority_witness_up w c false
  obtain ⟨h,z⟩ := priority_witness_up w c true
  refine ⟨Slim.select c f (Slim.select c g h),?_⟩
  rw [Slim.select_score,Slim.select_score]
  refine ⟨fun r m => (x r m).raise (le_max_left _ _),?_⟩
  intro r
  cases r
  · exact y.raise (le_max_of_le_right (le_max_left _ _))
  exact z.raise (le_max_of_le_right (le_max_right _ _))

end Units

end SquareFold
