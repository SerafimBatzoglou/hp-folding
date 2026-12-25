module

public import SquareFold.CutBlocks
public import SquareFold.SlotIntervals
public import SquareFold.SlotDraw
public import SquareFold.SlotFour
public import SquareFold.SlotTail
public import SquareFold.ReturnFour
public import SquareFold.ReturnTail
public import SquareFold.SlotWitness
public import SquareFold.ReturnWitness
public import SquareFold.BinWitness

/-! Paid comparisons within the uniform crossing bound. -/
@[expose] public section

namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ} {i j : ℕ}

theorem Setup.end_cap_up (h : Setup b T U V R) (many : 21 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 41 → R.card ≤ 20 := by
  obtain ⟨f,a⟩ := pay_up (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at a
  exact ⟨f,by omega⟩

end SquareFold.Swing.Window

namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem Setup.offerAt_up (h : Setup b T U V R) (k i j : ℕ) :
    ∃ f : Slim w, paid f b.sites < 2*k+1 →
      AllowedAt k i (V.card+1-j) (band U V i j).card R.card := by
  classical
  by_cases ne : (band U V i j).Nonempty
  case neg => exact ⟨Slim.blank w,fun _ p => (ne (Finset.card_pos.mp p)).elim⟩
  obtain ⟨L,H,q,l,r⟩ := h.ordered ne
  obtain ⟨f₁,a⟩ := q.single_up
  obtain ⟨f₂,c⟩ := q.rotate.rotate.single_up
  obtain ⟨f₃,d⟩ := q.mixed_up
  obtain ⟨f₄,e⟩ := q.rotate.mixed_up
  simp only [shift_card] at c e
  let F : Finset (Slim w) := {f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₁,by simp [F]⟩
  refine ⟨f,fun low _ => ?_⟩
  have top (z : Slim w) (m : z ∈ F) : (paid z b.sites:ℤ) < 2*k+1 :=
    by have := mx z m; omega
  have one := a.trans_lt (top _ (by simp [F]))
  have two := c.trans_lt (top _ (by simp [F]))
  have three := d.trans_lt (top _ (by simp [F]))
  have four := e.trans_lt (top _ (by simp [F]))
  refine ⟨?_,?_,?_⟩
  · omega
  · have g := Nat.add_le_add (min_le_min l (le_refl R.card))
      (min_le_min (show V.card+1-j ≤ H.card by omega) (le_refl (band U V i j).card))
    omega
  have g := Nat.add_le_add (min_le_min l (le_refl (band U V i j).card))
    (min_le_min (show V.card+1-j ≤ H.card by omega) (le_refl R.card))
  omega

theorem Setup.offer_up (h : Setup b T U V R) (i j : ℕ) :
    ∃ f : Slim w, paid f b.sites < 41 →
      Allowed i (V.card+1-j) (band U V i j).card R.card :=
  h.offerAt_up 20 i j

end SquareFold.Swing.Window

namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem Setup.cap_up (h : Setup b T U V R) (many : 21 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 41 →
      R.card ≤ 20 ∧ (28 ≤ V.card → 16 ≤ R.card → U.card+R.card+R.card ≤ 51) ∧
        (V.card = 27 → 14 ≤ R.card → U.card+R.card+R.card ≤ 52) := by
  classical
  let i := if 28 ≤ V.card then 5 else 7
  let j := if 28 ≤ V.card then 13 else 14
  obtain ⟨f₀,a⟩ := h.end_cap_up many
  obtain ⟨f₁,c⟩ := h.offer_up 0 i
  obtain ⟨f₂,d⟩ := h.offer_up i j
  obtain ⟨f₃,e⟩ := h.offer_up j 21
  obtain ⟨f₄,g⟩ := h.offer_up 21 (V.card+1)
  let F : Finset (Slim w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Slim w) (m : z ∈ F) : paid z b.sites < 41 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands U V i j (by unfold i j; split <;> decide) (by unfold j; split <;> decide)
  refine ⟨cap,?_,?_⟩
  · intro y r
    have endL := left.edge (Or.inr (by unfold i; split <;> omega)) cap
    have p := mid₁.first (c := 16) (by unfold i; split <;> omega) (by unfold j; split <;> omega) r
    have q := mid₂.second (c := 13) (by omega) (by unfold j; split <;> omega) (by omega)
    omega
  intro y r
  have endL := left.edge (Or.inr (by unfold i; split <;> omega)) cap
  have p := mid₁.first (c := 14) (by unfold i; split <;> omega) (by unfold j; split <;> omega) r
  have q := mid₂.second (c := 14) (by omega) (by unfold j; split <;> omega) r
  omega

end SquareFold.Swing.Window

namespace SquareFold.Swing
open SquareHP SquareFold.Units Middle
open Sites (Board)
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}
  {b : Board w} {T U V : Finset ℤ}

theorem final_bound_up (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) (many : 21 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 41 →
      ((finalGroup U V).card:ℤ) ≤ slotCap V.card U.card 0 := by
  obtain ⟨f,h⟩ := (final_setup t a g d).cap_up many
  refine ⟨f,fun low => ?_⟩
  obtain ⟨i,j,k⟩ := h low
  have eq := Finset.card_sdiff_add_card_eq_card (show finalGroup U V ⊆ U from Finset.filter_subset _ _)
  unfold slotCap
  split_ifs <;> omega

theorem bin_cap_up (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B)
    (l : A ⊆ D) (r : B ⊆ D) (many : 21 ≤ (mids rev B).card) :
    ∃ f : Slim w, paid f (Sites.board rev D).sites < 41 →
      (outX rev A B u:ℤ) ≤ slotCap (B.card-units B) (isolated A B).card (lost A B) := by
  let b := Sites.board rev D
  have t := tight_sites s d rev
  obtain ⟨a,g⟩ := groups l r rev
  have j := t.roll_card b.pos a.1 (u-1)
  obtain ⟨f,k⟩ := final_bound_up (b := b) (t.rolled (u-1) b.even)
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

namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem Setup.offerEven_up (h : Setup b T U V R) (k i j : ℕ) :
    ∃ f : Slim w, paid f b.sites < 2*k+2 →
      AllowedAt k i (V.card+1-j) (band U V i j).card R.card := by
  classical
  by_cases ne : (band U V i j).Nonempty
  case neg => exact ⟨Slim.blank w,fun _ p => (ne (Finset.card_pos.mp p)).elim⟩
  obtain ⟨L,H,q,l,r⟩ := h.ordered ne
  obtain ⟨f₁,a⟩ := q.single_up
  obtain ⟨f₂,c⟩ := q.rotate.rotate.single_up
  obtain ⟨f₃,d⟩ := q.mixed_up
  obtain ⟨f₄,e⟩ := q.rotate.mixed_up
  simp only [shift_card] at c e
  let F : Finset (Slim w) := {f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₁,by simp [F]⟩
  refine ⟨f,fun low _ => ?_⟩
  have top (z : Slim w) (m : z ∈ F) : (paid z b.sites:ℤ) < 2*k+2 :=
    by have := mx z m; omega
  have one := a.trans_lt (top _ (by simp [F]))
  have two := c.trans_lt (top _ (by simp [F]))
  have three := d.trans_lt (top _ (by simp [F]))
  have four := e.trans_lt (top _ (by simp [F]))
  refine ⟨?_,?_,?_⟩
  · omega
  · have g := Nat.add_le_add (min_le_min l (le_refl R.card))
      (min_le_min (show V.card+1-j ≤ H.card by omega) (le_refl (band U V i j).card))
    omega
  have g := Nat.add_le_add (min_le_min l (le_refl (band U V i j).card))
    (min_le_min (show V.card+1-j ≤ H.card by omega) (le_refl R.card))
  omega

theorem Setup.cap34_up (h : Setup b T U V R) (many : 22 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 34 →
      R.card ≤ 16 ∧ (11 ≤ R.card → U.card+R.card+R.card ≤ 42) ∧
        (12 ≤ R.card → U.card+R.card+R.card ≤ if 23 ≤ V.card then 40 else 41) := by
  classical
  let i : ℕ := 6
  let j := if 23 ≤ V.card then 12 else 11
  have j1 : 11 ≤ j := by unfold j; split <;> decide
  have j2 : j ≤ 12 := by unfold j; split <;> decide
  have j3 : 12 ≤ V.card+1-j := by unfold j; split <;> omega
  obtain ⟨f₀,earned⟩ := pay_up (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at earned
  have a : paid f₀ b.sites < 34 → R.card ≤ 16 := by omega
  obtain ⟨f₁,c⟩ := h.offerEven_up 16 0 i
  obtain ⟨f₂,d⟩ := h.offerEven_up 16 i j
  obtain ⟨f₃,e⟩ := h.offerEven_up 16 j 17
  obtain ⟨f₄,g⟩ := h.offerEven_up 16 17 (V.card+1)
  let F : Finset (Slim w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Slim w) (m : z ∈ F) : paid z b.sites < 34 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge16 (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands_at U V 17 i j (by unfold i; omega) (by omega)
  have endL := left.edge16 (Or.inr (by unfold i; omega)) cap
  refine ⟨cap,?_,?_⟩
  · intro r
    have p := mid₁.first16 (c := 11) le_rfl (by omega) r
    have q := mid₂.second16 (c := 11) (by omega) j1 r
    omega
  intro r
  have p := mid₁.first16 (c := 12) (by decide) j3 r
  have q := mid₂.second16 (c := j) (by omega) le_rfl (by omega)
  unfold j at *
  split_ifs at * <;> omega

end SquareFold.Swing.Window

namespace SquareFold.Swing
open SquareHP SquareFold.Units Middle
open Sites (Board)
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}
  {b : Board w} {T U V : Finset ℤ}

theorem final_bound34_up (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) (many : 22 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 34 →
      ((finalGroup U V).card:ℤ) ≤ cap34 V.card U.card 0 := by
  obtain ⟨f,h⟩ := (final_setup t a g d).cap34_up many
  refine ⟨f,fun low => ?_⟩
  obtain ⟨i,j,k⟩ := h low
  have eq := Finset.card_sdiff_add_card_eq_card (show finalGroup U V ⊆ U from Finset.filter_subset _ _)
  unfold cap34
  split_ifs at * <;> omega

theorem bin_cap34_up (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B)
    (l : A ⊆ D) (r : B ⊆ D) (many : 22 ≤ (mids rev B).card) :
    ∃ f : Slim w, paid f (Sites.board rev D).sites < 34 →
      (outX rev A B u:ℤ) ≤ cap34 (B.card-units B) (isolated A B).card (lost A B) := by
  let b := Sites.board rev D
  have t := tight_sites s d rev
  obtain ⟨a,g⟩ := groups l r rev
  have j := t.roll_card b.pos a.1 (u-1)
  obtain ⟨f,k⟩ := final_bound34_up (b := b) (t.rolled (u-1) b.even)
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

namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (slotCap)
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

theorem free_price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, FreePrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
  change FreePrice rev A B _
  intro _ W low many
  unfold Slim.score at low
  rw [Slim.restore_paid] at low
  have eq : (B.card:ℤ)-units B = (mids rev B).card := by have := mid_count rev B; omega
  rw [eq] at many ⊢
  have := h W (by change (paid f (Drawing.readSites rev (selected w c)):ℤ) < W; omega) many
  exact this

theorem slot_demand_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, SlotDemand rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
  case neg => exact ⟨Slim.blank w,fun _ h => (many h).elim⟩
  have mc : 21 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap_up s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  obtain ⟨g,j⟩ := free_price_up w c rev
  refine ⟨Slim.select c g (Slim.restore rev f),?_⟩
  change SlotDemand rev A B _
  rw [Slim.select_score]
  intro low _
  obtain ⟨lo,hi⟩ := max_lt_iff.mp low
  refine ⟨fun two => j two 41 lo (by change 41 ≤ 2*((B.card:ℤ)-units B); omega),?_⟩
  unfold Slim.score at hi
  rw [Slim.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 41
    omega))

theorem slot_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, SlotPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := slot_demand_up w c false
  obtain ⟨g,b⟩ := slot_demand_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing

namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (cap34)
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

theorem rank_demand_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, RanksDemand rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
  by_cases many : 22 ≤ (B.card:ℤ)-units B
  case neg => exact ⟨Slim.blank w,fun _ h => (many h).elim⟩
  have mc : 22 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap34_up s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  refine ⟨Slim.restore rev f,?_⟩
  change RanksDemand rev A B _
  intro hi _
  unfold Slim.score at hi
  rw [Slim.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 34
    omega))

theorem rank_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, RanksPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := rank_demand_up w c false
  obtain ⟨g,b⟩ := rank_demand_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

theorem free_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, FreePrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := free_price_up w c false
  obtain ⟨g,b⟩ := free_price_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing

namespace SquareFold.Swing
open SquareHP SquareFold.Units
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

theorem joined_fold_up (w : Word) (c : ℕ) (rev : Bool) (u v : ℤ) :
    let A := (arms w c).1
    let B := (arms w c).2
    u < v → u+1 ∈ armB rev B → v+1 ∈ armB rev B →
    ∃ f : Slim w, ∀ W : ℤ, Slim.score c f < W → W ≤ 2*((B.card:ℤ)-units B) →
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
  obtain ⟨f,h⟩ := two_blocks_up (b := Sites.board rev (selected w c))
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
  refine ⟨Slim.restore rev f,?_⟩
  intro W low many
  unfold Slim.score at low
  rw [Slim.restore_paid] at low
  have eq : (B.card:ℤ)-units B = (mids rev B).card := by have := mid_count rev B; omega
  rw [eq] at many ⊢
  have := h W (by change (paid f (Drawing.readSites rev (selected w c)):ℤ) < W; omega) many
  have h' := picked_size rev A B (show u+1 ≠ v+1 by omega)
  omega

theorem pair_demand_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, PairDemand rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  let K := armB rev B
  let D := (K ×ˢ K).filter (fun p => p.1 < p.2)
  let val := fun p : ℤ × ℤ => (outX rev A B p.1:ℤ)+outX rev A B p.2
  have somePair : ∃ f : Slim w, ∀ W : ℤ, Slim.score c f < W → W ≤ 2*((B.card:ℤ)-units B) →
      ∀ p ∈ D, val p ≤ lost A B+allowance W (B.card-units B) := by
    by_cases ne : D.Nonempty
    case neg => exact ⟨Slim.blank w,fun _ _ _ p m => (ne ⟨p,m⟩).elim⟩
    obtain ⟨⟨u,v⟩,m,mx⟩ := Finset.exists_max_image _ val ne
    obtain ⟨t,h⟩ := Finset.mem_filter.mp m
    obtain ⟨l,r⟩ := Finset.mem_product.mp t
    change u < v at h
    obtain ⟨f,a⟩ := joined_fold_up w c rev (u-1) (v-1) (by omega)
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

theorem pair_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, PairPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := pair_demand_up w c false
  obtain ⟨g,b⟩ := pair_demand_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
