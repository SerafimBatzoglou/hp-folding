module

public import SquareFold.CutReturn
public import SquareFold.Thin
public import SquareFold.ThinFold
public import SquareFold.HalfBlock
public import SquareFold.SixTrial
public import SquareFold.SixPrice
public import SquareFold.SiteTrial
public import SquareFold.SitePrice
public import SquareFold.ReturnBill
public import SquareFold.ReturnPrice

/-! Paid comparisons within the uniform crossing bound. -/
@[expose] public section

namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Sites (Board)

variable {w : Word} {b : Board w} {i : Bool} {T A B C D U V : Finset ℤ}

theorem Four.thin_up (h : Four b i T A B C D) :
    ∃ f : Slim w, paid f b.sites < 26 → 17 ≤ A.card+C.card → Thin B.card D.card := by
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
  refine ⟨f,fun low large => ?_⟩
  have top (g : Slim w) (m : g ∈ F) : (paid g b.sites:ℤ) < 26 :=
    lt_of_le_of_lt (Int.ofNat_le.mpr (best g m)) (by omega)
  exact thin_of_six large (a.trans_lt (top _ (by simp [F]))) (c.trans_lt (top _ (by simp [F])))
    (d.trans_lt (top _ (by simp [F]))) (e.trans_lt (top _ (by simp [F])))
    (one.trans_lt (top _ (by simp [F]))) (two.trans_lt (top _ (by simp [F])))

theorem thin_blocks_up (t : Tight b.n T) (a : Group b T false V) (c : Group b T true U)
    (u v : ℤ)
    (f : Before (front (V.image (roll b.n u)) v) (front (U.image (roll b.n u)) v))
    (g : Before (back (V.image (roll b.n u)) v) (back (U.image (roll b.n u)) v)) :
    ∃ z : Slim w, paid z b.sites < 26 → 17 ≤ V.card →
      Thin (front (U.image (roll b.n u)) v).card (back (U.image (roll b.n u)) v).card := by
  let X := U.image (roll b.n u)
  let Y := V.image (roll b.n u)
  have h : Four b false (T.image (roll b.n u)) (front Y v) (front X v) (back Y v) (back X v) :=
    ⟨t.rolled u b.even,(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),f,split_at _ _ _,split_at _ _ _,
     split_at _ _ _,split_at _ _ _,g⟩
  have z := h.thin_up
  rw [split_card] at z
  unfold Y at z
  rw [t.roll_card b.pos a.1] at z
  exact z

end SquareFold.Swing

namespace SquareFold.Swing
open SquareHP SquareFold.Units
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x u v : ℤ}

theorem thin_fold_up (w : Word) (c : ℕ) (rev : Bool) (u v : ℤ) :
    let A := (arms w c).1
    let B := (arms w c).2
    u < v → u+1 ∈ armB rev B → v+1 ∈ armB rev B →
    ∃ f : Slim w, Slim.score c f < 26 → 17 ≤ (mids rev B).card →
      Thin (oneBin rev A B (u+1)).card (oneBin rev A B (v+1)).card := by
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
  obtain ⟨f,h⟩ := thin_blocks_up (b := Sites.board rev (selected w c))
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
  refine ⟨Slim.restore rev f,fun low many => thin_positions s d uv left right (h ?_ many)⟩
  unfold Slim.score at low
  rw [Slim.restore_paid] at low
  change paid f (Drawing.readSites rev (selected w c)) < 26
  omega

end SquareFold.Swing

namespace SquareFold.Units
open SquareHP Cuts Middle

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {c : ℕ}

theorem half_witness_up (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2)
    (s : ArcSeparated rev A B) (free : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j) :
    ∃ f : Slim w, blockValue A B ≤ Slim.score c f ∧ halfValue A B ≤ 2*Slim.score c f+1 := by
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
  unfold halfValue blockValue
  dsimp only
  by_cases ne : (armA rev U).Nonempty
  · have := half_price d ((s.mono u t).split ne) no (e false) (eu.trans et.symm)
    have := full_price d ((s.mono u t).split ne) no (e false) (eu.trans et.symm)
    unfold n at *
    omega
  rw [← Finset.card_pos,cardA] at ne
  unfold n at *
  unfold Slim.score
  omega

namespace Arc
variable {s t : Finset ℤ}

theorem Safe.six_limit_up (ok : Safe s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Slim w, ∀ W k : ℤ, Slim.score c f < W → 3*((s.card:ℤ)-count s) ≤ W →
      3*W+k+1 ≤ 5*(count s:ℤ)+s.card →
      2*(count t:ℤ)-t.card ≤ k+2 → (t.card:ℤ)+(s.card-count s) ≤ W-1 := by
  obtain ⟨A,a,rfl⟩ := indices l
  obtain ⟨B,b,rfl⟩ := indices r
  have no : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j := by
    intro i m j n edge
    have := ok.free _ (Finset.mem_image_of_mem _ m) _ (Finset.mem_image_of_mem _ n)
    have := signed_bond rev edge
    omega
  obtain ⟨f,earned⟩ := half_witness_up a b (rev := rev) ok.ordered no
  refine ⟨f,?_⟩
  simp only [X_card,X_count]
  intro W k low few enough singles
  obtain ⟨base,half⟩ := earned
  unfold blockValue at base
  unfold halfValue at half
  dsimp only at base half
  have := limits A
  have := limits B
  omega

end Arc
end SquareFold.Units

namespace SquareFold.Middle

end SquareFold.Middle

namespace SquareFold.Units.Arc
open SquareHP Middle
variable {w : Word} {c : ℕ} {rev : Bool} {s t R : Finset ℤ} {u : ℤ}

theorem Gap.six_trial_up (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Slim w, ∀ W : ℤ, Slim.score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*sixTarget W (2*(count t:ℤ)-t.card) ≤ count s →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s)+1 := by
  have pos : 0 < (heads s).card := Finset.card_pos.mpr ⟨_,g.head⟩
  obtain ⟨v,a,z⟩ := cut (heads s) (u+1) (n := (heads s).card/2) (by omega)
  obtain ⟨p,i,q,b,e⟩ := extremes ne v
  have n : v ∉ t := Finset.disjoint_left.mp d (head_mem a)
  obtain ⟨f,first⟩ := (g.early_safe h a i t).six_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',second⟩ := (g.late_safe h a b n).six_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨Slim.select c f f',?_⟩
  intro W low few size
  rw [Slim.select_score] at low
  have := early_units s u v
  have := late_units s u v
  rw [card_heads] at z
  have := both_sites s u v
  have := pair_count (early s u v)
  have := pair_count (late s u v)
  unfold sixTarget at size
  have one := first W (2*(count t:ℤ)-t.card) (by omega) (by omega) (by omega) (back_clip j n p)
  have two := second W (2*(count t:ℤ)-t.card) (by omega) (by omega) (by omega) (front_clip j v q)
  have := total_outside sub i e fun y hy => (g.space y hy v (head_mem a)).2.2
  omega

theorem Gap.six_shift_up (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    let z := matrix s (reflect (-1) t)
    let k := 2*(count t:ℤ)-t.card
    ∃ f : Slim w, ∀ W : ℤ, Slim.score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*sixTarget W k + 2*(s.card-count s) - (marks s (reflect (-1) t)).card +
        (z.A+z.n) < count s →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s) := by
  intro z k
  let gap := (count s:ℤ) - (2*((s.card:ℤ)-count s) -
    (marks s (reflect (-1) t)).card + (z.A+z.n))
  have kn : 0 ≤ k := by have := cover t; unfold k; omega
  by_cases size : 3 ≤ gap
  case neg =>
    refine ⟨Slim.blank w,?_⟩
    intro W low _ ok
    unfold sixTarget at ok
    unfold gap at size
    unfold Slim.score at low
    omega
  let n := ((gap-1)/2).toNat
  have nk : (n:ℤ) = (gap-1)/2 := Int.toNat_of_nonneg (by omega)
  have np : 0 < n := by omega
  obtain ⟨v,a,vl,vr,ok⟩ := central_head s t u n (by
    have := pair_count s
    change _ + (z.A+z.n) < _
    unfold gap at nk
    omega)
  obtain ⟨b,m,e⟩ := cut (heads s) (u+1) (n := slot (heads s) (u+1) v+1)
    (by rw [card_heads]; omega)
  obtain ⟨p,i,q,o,ext⟩ := extremes ne v
  have nv : v ∉ t := Finset.disjoint_left.mp d (head_mem a)
  have nb : b ∉ t := Finset.disjoint_left.mp d (head_mem m)
  obtain ⟨f,one⟩ := (g.early_safe h m i t).six_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',two⟩ := (g.late_safe h a o nv).six_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨Slim.select c f f',?_⟩
  intro W low few okW
  have hi : 3*W+k+1 ≤ 6*(n:ℤ) := by
    unfold sixTarget at okW
    unfold gap at nk
    omega
  rw [Slim.select_score] at low
  have := early_units s u b
  have := late_units s u v
  have := both_sites s u b
  have := both_sites s u v
  have := early_units s u v
  have := late_units s u b
  have := pair_count (early s u b)
  have := pair_count (early s u v)
  have := pair_count (late s u b)
  have := pair_count (late s u v)
  have x := one W k (by omega) (by omega) (by omega) (back_clip j nb p)
  have y := two W k (by omega) (by omega) (by omega) (front_clip j v q)
  have := omit_one a m e
  have := g.shift_outside h sub d a m e ok i o ext
  omega

end SquareFold.Units.Arc

namespace SquareFold.Middle

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

theorem six_price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, SixPrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).six_trial_up (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      obtain ⟨f',g'⟩ := (Arc.actual_gap d h).six_shift_up (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      simp only [X_card,X_count] at g g'
      refine ⟨Slim.select c f f',?_⟩
      rw [Slim.select_score]
      intro W low few r m
      have le := Int.ofNat_le.mpr (mx r m).2
      exact ⟨fun big => le.trans (g W (by omega) few big),
        fun big => le.trans (g' W (by omega) few big)⟩
    refine ⟨Slim.blank w,fun _ _ _ r m => ?_⟩
    have := mx r m
    omega
  refine ⟨Slim.blank w,fun _ _ _ r mr => ?_⟩
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
  rw [Finset.mem_sort] at m
  exact (ne ⟨_,(Finset.mem_filter.mp m).1⟩).elim

theorem six_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, SixPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨a,i⟩ := six_price_up w c false
  obtain ⟨b,j⟩ := six_price_up w c true
  refine ⟨Slim.select c a b,?_⟩
  rw [Slim.select_score]
  intro rev
  cases rev
  · exact i.raise (le_max_left _ _)
  exact j.raise (le_max_right _ _)

end SquareFold.Units

namespace SquareFold.Units.Arc
open SquareHP Middle

variable {w : Word} {c : ℕ} {rev : Bool} {s t R : Finset ℤ} {u : ℤ}

theorem Gap.site_trial_up (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Slim w, ∀ W : ℤ, Slim.score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*(W+(2*(count t:ℤ)-t.card))+5 ≤ (count s:ℤ)+s.card →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s)+2 := by
  by_cases big : 3 ≤ weight s
  case neg =>
    refine ⟨Slim.blank w,?_⟩
    intro W low _ size
    have := cover t
    unfold weight at big
    unfold Slim.score at low
    omega
  obtain ⟨z,m⟩ := ne
  obtain ⟨v,a,lateBig,earlyBig⟩ := site_bisect s z big
  unfold weight at lateBig earlyBig
  obtain ⟨p,i,q,b,e⟩ := extremes ⟨z,m⟩ v
  have n : v ∉ t := Finset.disjoint_left.mp d a
  obtain ⟨f,first⟩ := (g.rest_safe h a m i t).weight_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',second⟩ := (g.prior_safe h a m b n).weight_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨Slim.select c f f',?_⟩
  intro W low few size
  rw [Slim.select_score] at low
  have := total_outside sub i e fun y hy => (g.space y hy v a).2.2
  have := one_crossing h a (g.space _ m)
  have := doubles_sub (restSites s z v) (show restSites s z v ⊆ s from Finset.filter_subset _ _)
  have := doubles_sub (priorSites s z v) (show priorSites s z v ⊆ s from Finset.filter_subset _ _)
  have aa := pair_count (restSites s z v)
  have bb := pair_count (priorSites s z v)
  have := pair_count s
  have one := first W (2*(count t:ℤ)-t.card) (by omega) (by omega) (by omega) (back_clip j n p)
  have two := second W (2*(count t:ℤ)-t.card) (by omega) (by omega) (by omega) (front_clip j v q)
  omega

end SquareFold.Units.Arc

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

theorem site_price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, SitePrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).site_trial_up (evenSpace_X a rev) (evenSpace_X b rev) p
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

theorem site_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, SitePrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨a,i⟩ := site_price_up w c false
  obtain ⟨b,j⟩ := site_price_up w c true
  refine ⟨Slim.select c a b,?_⟩
  rw [Slim.select_score]
  intro rev
  cases rev
  · exact i.raise (le_max_left _ _)
  exact j.raise (le_max_right _ _)

end SquareFold.Units

namespace SquareFold.Sites
open SquareHP SquareFold.Units
variable {s t : Finset ℤ} {w : Word} {b : Board w} {start k : ℤ} {q : ℤ × ℤ}
  {post : ℤ × ℤ → ℤ}

theorem return_price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, ReturnPrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  let s := (arms w c).1
  let t := (arms w c).2
  let choices := Cuts.cuts (armA rev s) (armB rev t)
  let val := Cuts.bill (armA rev s) (armB rev t) (tableBase rev s t true)
    (improved (X rev s) (Y rev t))
  by_cases yes : choices.Nonempty
  · obtain ⟨i,_,best⟩ := Finset.exists_max_image choices val yes
    have top : ∃ f : Slim w, val i ≤ 2*Slim.score c f+1 := by
      by_cases high : 5 < val i
      · obtain ⟨f,q⟩ := Frame.improved_up (b := board rev (selected w c)) (k := i)
          (selected_frame w c rev) high
        exact ⟨Slim.restore rev f,by rwa [Slim.score,Slim.restore_paid]⟩
      exact ⟨Slim.blank w,by unfold Slim.score; omega⟩
    obtain ⟨f,hf⟩ := top
    exact ⟨f,fun k h => (best k h).trans hf⟩
  exact ⟨Slim.blank w,fun k h => (yes ⟨k,h⟩).elim⟩

end SquareFold.Sites

namespace SquareFold.Units
open SquareHP Large Cuts
open Sites (ReturnPrice improved exposed)
variable {w : Word} {s t : Finset (Idx w)} {v v' : ℤ} {rev : Bool}
open scoped Classical

theorem return_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, ReturnPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,e⟩ := Sites.return_price_up w c false
  obtain ⟨g,h⟩ := Sites.return_price_up w c true
  refine ⟨Slim.select c f g,?_⟩
  intro r
  rw [Slim.select_score]
  cases r
  · exact return_raise e (le_max_left _ _)
  exact return_raise h (le_max_right _ _)

end SquareFold.Units
