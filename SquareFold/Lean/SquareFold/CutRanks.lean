module

public import SquareFold.CutSites
public import SquareFold.LinkFour
public import SquareFold.LinkRanks
public import SquareFold.Triple
public import SquareFold.SingleFour
public import SquareFold.SingleRanks
public import SquareFold.DualCutFour
public import SquareFold.DualCutTail
public import SquareFold.DualCutWitness
public import SquareFold.ShiftTrial
public import SquareFold.ShiftPrice

/-! Paid comparisons within the uniform crossing bound. -/
@[expose] public section

namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem Setup.cap26_up (h : Setup b T U V R) (many : 17 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 26 →
      R.card ≤ 12 ∧ (9 ≤ R.card → U.card+R.card+R.card ≤ 30) ∧
        (10 ≤ R.card → U.card+R.card+R.card ≤ if 18 ≤ V.card then 29 else 30) := by
  classical
  let i : ℕ := 5
  let j : ℕ := 9
  have j1 : 9 ≤ j := le_rfl
  have j2 : j ≤ 9 := le_rfl
  have j3 : 9 ≤ V.card+1-j := by omega
  obtain ⟨f₀,earned⟩ := pay_up (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at earned
  have a : paid f₀ b.sites < 26 → R.card ≤ 12 := by omega
  obtain ⟨f₁,c⟩ := h.offerEven_up 12 0 i
  obtain ⟨f₂,d⟩ := h.offerEven_up 12 i j
  obtain ⟨f₃,e⟩ := h.offerEven_up 12 j 13
  obtain ⟨f₄,g⟩ := h.offerEven_up 12 13 (V.card+1)
  let F : Finset (Slim w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Slim w) (m : z ∈ F) : paid z b.sites < 26 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge12 (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands_at U V 13 i j (by unfold i; omega) (by omega)
  have endL := left.edge12 (Or.inr (by unfold i; omega)) cap
  refine ⟨cap,?_,?_⟩
  · intro r
    have p := mid₁.first12 (c := 9) (by decide) j3 r
    have q := mid₂.second12 (c := 9) (by omega) j1 r
    omega
  intro r
  have q := mid₂.second12 (c := 9) (by omega) j1 (by omega)
  split
  · have p := mid₁.first12 (c := 10) (by decide) (by omega) r
    omega
  have p := mid₁.first12 (c := 9) (by decide) j3 (by omega)
  omega

end SquareFold.Swing.Window

namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (cap26)
open Sites (Board)
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}
  {b : Board w} {T U V : Finset ℤ}

theorem final_bound26_up (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) (many : 17 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 26 →
      ((finalGroup U V).card:ℤ) ≤ cap26 V.card U.card 0 := by
  obtain ⟨f,h⟩ := (final_setup t a g d).cap26_up many
  refine ⟨f,fun low => ?_⟩
  obtain ⟨i,j,k⟩ := h low
  have eq := Finset.card_sdiff_add_card_eq_card (show finalGroup U V ⊆ U from Finset.filter_subset _ _)
  unfold cap26
  split_ifs at * <;> omega

theorem bin_cap26_up (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B)
    (l : A ⊆ D) (r : B ⊆ D) (many : 17 ≤ (mids rev B).card) :
    ∃ f : Slim w, paid f (Sites.board rev D).sites < 26 →
      (outX rev A B u:ℤ) ≤ cap26 (B.card-units B) (isolated A B).card (lost A B) := by
  let b := Sites.board rev D
  have t := tight_sites s d rev
  obtain ⟨a,g⟩ := groups l r rev
  have j := t.roll_card b.pos a.1 (u-1)
  obtain ⟨f,k⟩ := final_bound26_up (b := b) (t.rolled (u-1) b.even)
    (a.rolled (u-1)) (g.rolled (u-1)) (disjoint_roll s d rev (u-1)) (j.symm ▸ many)
  refine ⟨f,fun low => ?_⟩
  have cap := k low
  have z := bin_lower s d h
  dsimp only at z
  change (↑(finalGroup ((free rev A B).image (roll (Sites.period w) (u-1)))
    ((mids rev B).image (roll (Sites.period w) (u-1)))).card:ℤ) ≤ cap26 (↑((mids rev B).image (roll (Sites.period w) (u-1))).card)
    (↑((free rev A B).image (roll (Sites.period w) (u-1))).card) 0 at cap
  rw [j,t.roll_card b.pos g.1] at cap
  have := free_total rev A B
  have := mid_count rev B
  unfold cap26 at cap ⊢
  split_ifs at * <;> omega

variable {z z' : ℤ}

theorem small_rank_demand_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, SmallRanksDemand rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
  by_cases many : 17 ≤ (B.card:ℤ)-units B
  case neg => exact ⟨Slim.blank w,fun _ h => (many h).elim⟩
  have mc : 17 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap26_up s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  refine ⟨Slim.restore rev f,?_⟩
  change SmallRanksDemand rev A B _
  intro hi _
  unfold Slim.score at hi
  rw [Slim.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 26
    omega))

theorem small_rank_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, SmallRanksPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := small_rank_demand_up w c false
  obtain ⟨g,b⟩ := small_rank_demand_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing

namespace SquareFold.Swing
open SquareHP SquareFold.Units
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

theorem triple_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, Triple rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  let M := armB rev B
  let K := M.filter fun x => 0 < outX rev A B x
  by_cases count : (lengthsX rev A B).length = 3
  case neg => exact ⟨Slim.blank w,fun _ _ e => (count e).elim⟩
  change (bins M (outX rev A B)).length = 3 at count
  rw [bins,List.length_map,Finset.length_sort] at count
  obtain ⟨u,v,t,uv,ut,vt,e⟩ := Finset.card_eq_three.mp (show K.card = 3 from count)
  have sub : ({u,v,t} : Finset ℤ) ⊆ M := e ▸ (show K ⊆ M from Finset.filter_subset _ _)
  have i : u ∈ M := sub (by simp)
  have j : v ∈ M := sub (by simp)
  have k : t ∈ M := sub (by simp)
  let N := fun u => (oneBin rev A B u).card
  have pair {x y : ℤ} (l : x ∈ M) (r : y ∈ M) (ne : x ≠ y) :
      ∃ f : Slim w, Slim.score c f < 26 → 17 ≤ (mids rev B).card → Thin (N x) (N y) := by
    rcases lt_or_gt_of_ne ne with a|a
    · simpa only [sub_add_cancel] using thin_fold_up w c rev (x-1) (y-1) (by omega)
        (by rw [sub_add_cancel]; exact l) (by rw [sub_add_cancel]; exact r)
    obtain ⟨f,b⟩ := thin_fold_up w c rev (y-1) (x-1) (by omega)
      (by rw [sub_add_cancel]; exact r) (by rw [sub_add_cancel]; exact l)
    rw [sub_add_cancel,sub_add_cancel] at b
    exact ⟨f,fun lo many => (b lo many).rev⟩
  obtain ⟨f₁,a⟩ := pair i j uv
  obtain ⟨f₂,b⟩ := pair i k ut
  obtain ⟨f₃,g⟩ := pair j k vt
  refine ⟨Slim.select c f₁ (Slim.select c f₂ f₃),?_⟩
  change Triple rev A B _
  intro low many _
  rw [Slim.select_score,Slim.select_score] at low
  have sum := three_thin (a (by omega) many) (b (by omega) many) (g (by omega) many)
  let U := oneBin rev A B u
  let V := oneBin rev A B v
  let T := oneBin rev A B t
  have cover : free rev A B ⊆ U ∪ V ∪ T := by
    intro x m
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨cen,iso⟩ := Finset.mem_inter.mp h
    have own : ownerX rev B p ∈ M := by
      rw [show M = reflect (-1) (heads (Y rev B)) from rfl,reflected,ownerX,sub_sub_cancel]
      exact predecessor_mem ⟨_,reflected.mp i⟩ _
    have ok : ownerX rev B p ∈ K := Finset.mem_filter.mpr
      ⟨own,Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨iso,rfl⟩⟩⟩
    rw [e,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ok
    rw [Finset.mem_union,Finset.mem_union]
    have has (y : ℤ) (eq : ownerX rev B p = y) : coord rev p ∈ oneBin rev A B y :=
      Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨cen,Finset.mem_filter.mpr ⟨iso,eq⟩⟩)
    rcases ok with q|q|q
    · exact Or.inl (Or.inl (has u q))
    · exact Or.inl (Or.inr (has v q))
    exact Or.inr (has t q)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans sum))

theorem triple_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, TriplePrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := triple_up w c false
  obtain ⟨g,b⟩ := triple_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing

namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem Setup.cap22_up (h : Setup b T U V R) (many : 14 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 22 →
      R.card ≤ 10 ∧ (7 ≤ R.card → U.card+R.card+R.card ≤ 26) ∧
        (8 ≤ R.card → U.card+R.card+R.card ≤ if 15 ≤ V.card then 24 else 25) := by
  classical
  let i : ℕ := 4
  let j : ℕ := 8
  have j1 : 8 ≤ j := le_rfl
  have j2 : j ≤ 8 := le_rfl
  have j3 : 7 ≤ V.card+1-j := by omega
  obtain ⟨f₀,earned⟩ := pay_up (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at earned
  have a : paid f₀ b.sites < 22 → R.card ≤ 10 := by omega
  obtain ⟨f₁,c⟩ := h.offerEven_up 10 0 i
  obtain ⟨f₂,d⟩ := h.offerEven_up 10 i j
  obtain ⟨f₃,e⟩ := h.offerEven_up 10 j 11
  obtain ⟨f₄,g⟩ := h.offerEven_up 10 11 (V.card+1)
  let F : Finset (Slim w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Slim w) (m : z ∈ F) : paid z b.sites < 22 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge10 (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands_at U V 11 i j (by unfold i; omega) (by omega)
  have endL := left.edge10 (Or.inr (by unfold i; omega)) cap
  refine ⟨cap,?_,?_⟩
  · intro r
    have p := mid₁.first10 (c := 7) (by decide) j3 r
    have q := mid₂.second10 (c := 7) (by omega) (by omega) r
    omega
  intro r
  have q := mid₂.second10 (c := 8) (by omega) j1 (by omega)
  split
  · have p := mid₁.first10 (c := 8) (by decide) (by omega) r
    omega
  have p := mid₁.first10 (c := 7) (by decide) j3 (by omega)
  omega

end SquareFold.Swing.Window

namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (cap22)
open Sites (Board)
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}
  {b : Board w} {T U V : Finset ℤ}

theorem final_bound22_up (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) (many : 14 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 22 →
      ((finalGroup U V).card:ℤ) ≤ cap22 V.card U.card 0 := by
  obtain ⟨f,h⟩ := (final_setup t a g d).cap22_up many
  refine ⟨f,fun low => ?_⟩
  obtain ⟨i,j,k⟩ := h low
  have eq := Finset.card_sdiff_add_card_eq_card (show finalGroup U V ⊆ U from Finset.filter_subset _ _)
  unfold cap22
  split_ifs at * <;> omega

theorem bin_cap22_up (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B)
    (l : A ⊆ D) (r : B ⊆ D) (many : 14 ≤ (mids rev B).card) :
    ∃ f : Slim w, paid f (Sites.board rev D).sites < 22 →
      (outX rev A B u:ℤ) ≤ cap22 (B.card-units B) (isolated A B).card (lost A B) := by
  let b := Sites.board rev D
  have t := tight_sites s d rev
  obtain ⟨a,g⟩ := groups l r rev
  have j := t.roll_card b.pos a.1 (u-1)
  obtain ⟨f,k⟩ := final_bound22_up (b := b) (t.rolled (u-1) b.even)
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

theorem short_rank_demand_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, ShortRanksDemand rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
  case neg => exact ⟨Slim.blank w,fun _ h => (many h).elim⟩
  have mc : 14 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap22_up s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  refine ⟨Slim.restore rev f,?_⟩
  change ShortRanksDemand rev A B _
  intro hi _
  unfold Slim.score at hi
  rw [Slim.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 22
    omega))

theorem short_rank_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, ShortRanksPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := short_rank_demand_up w c false
  obtain ⟨g,b⟩ := short_rank_demand_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing

namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem Setup.cap29_up (h : Setup b T U V R) (many : 19 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 29 →
      R.card ≤ 14 ∧ (10 ≤ R.card → U.card+R.card+R.card ≤ 36) ∧
        (20 ≤ V.card → 11 ≤ R.card → U.card+R.card+R.card ≤ 35) := by
  classical
  let i : ℕ := 5
  let j : ℕ := 10
  obtain ⟨f₀,earned⟩ := pay_up (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at earned
  have a : paid f₀ b.sites < 29 → R.card ≤ 14 := by omega
  obtain ⟨f₁,c⟩ := h.offerAt_up 14 0 i
  obtain ⟨f₂,d⟩ := h.offerAt_up 14 i j
  obtain ⟨f₃,e⟩ := h.offerAt_up 14 j 15
  obtain ⟨f₄,g⟩ := h.offerAt_up 14 15 (V.card+1)
  let F : Finset (Slim w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Slim w) (m : z ∈ F) : paid z b.sites < 29 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands_at U V 15 i j (by decide) (by decide)
  have endL := left.edge (Or.inr (by unfold i; omega)) cap
  have right : 10 ≤ R.card → (band U V j 15).card ≤ 4 := by
    intro r
    have := mid₂.second (c := 10) (by omega) le_rfl r
    omega
  refine ⟨cap,?_,?_⟩
  · intro r
    have p := mid₁.first (c := 10) le_rfl (by unfold j; omega) r
    have q := right r
    omega
  intro y r
  have p := mid₁.first (c := 11) (by decide) (by unfold j; omega) r
  have q := right (by omega)
  omega

end SquareFold.Swing.Window

namespace SquareFold.Swing
open SquareHP SquareFold.Units Middle
open Sites (Board)
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}
  {b : Board w} {T U V : Finset ℤ}

theorem final_bound29_up (t : Tight b.n T) (a : Group b T false V) (g : Group b T true U)
    (d : Disjoint U V) (many : 19 ≤ V.card) :
    ∃ f : Slim w, paid f b.sites < 29 →
      ((finalGroup U V).card:ℤ) ≤ cap29 V.card U.card 0 := by
  obtain ⟨f,h⟩ := (final_setup t a g d).cap29_up many
  refine ⟨f,fun low => ?_⟩
  obtain ⟨i,j,k⟩ := h low
  have eq := Finset.card_sdiff_add_card_eq_card (show finalGroup U V ⊆ U from Finset.filter_subset _ _)
  unfold cap29
  split_ifs <;> omega

theorem bin_cap29_up (s : Alignment.Sides A B) (d : Disjoint A B) (h : u ∈ armB rev B)
    (l : A ⊆ D) (r : B ⊆ D) (many : 19 ≤ (mids rev B).card) :
    ∃ f : Slim w, paid f (Sites.board rev D).sites < 29 →
      (outX rev A B u:ℤ) ≤ cap29 (B.card-units B) (isolated A B).card (lost A B) := by
  let b := Sites.board rev D
  have t := tight_sites s d rev
  obtain ⟨a,g⟩ := groups l r rev
  have j := t.roll_card b.pos a.1 (u-1)
  obtain ⟨f,k⟩ := final_bound29_up (b := b) (t.rolled (u-1) b.even)
    (a.rolled (u-1)) (g.rolled (u-1)) (disjoint_roll s d rev (u-1)) (j.symm ▸ many)
  refine ⟨f,fun low => ?_⟩
  have cap := k low
  have z := bin_lower s d h
  dsimp only at z
  change (↑(finalGroup ((free rev A B).image (roll (Sites.period w) (u-1)))
    ((mids rev B).image (roll (Sites.period w) (u-1)))).card:ℤ) ≤ cap29 (↑((mids rev B).image (roll (Sites.period w) (u-1))).card)
    (↑((free rev A B).image (roll (Sites.period w) (u-1))).card) 0 at cap
  rw [j,t.roll_card b.pos g.1] at cap
  have := free_total rev A B
  have := mid_count rev B
  unfold cap29 at cap ⊢
  split_ifs at * <;> omega

end SquareFold.Swing

namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Middle (cap29)
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

theorem cap_demand_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, CapDemand rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
  by_cases many : 19 ≤ (B.card:ℤ)-units B
  case neg => exact ⟨Slim.blank w,fun _ h => (many h).elim⟩
  have mc : 19 ≤ (mids rev B).card := by have := mid_count rev B; omega
  obtain ⟨v,p⟩ := Finset.card_pos.mp (show 0 < (mids rev B).card by omega)
  obtain ⟨u,h,mx⟩ := Finset.exists_max_image (armB rev B) (outX rev A B)
    ⟨v+1,(mid_endpoints p).2.2⟩
  obtain ⟨f,k⟩ := bin_cap29_up s d h (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) mc
  refine ⟨Slim.restore rev f,?_⟩
  change CapDemand rev A B _
  intro hi _
  unfold Slim.score at hi
  rw [Slim.restore_paid] at hi
  exact fun i m => (Int.ofNat_le.mpr (mx i m)).trans (k (by
    change paid f (Drawing.readSites rev (selected w c)) < 29
    omega))

theorem cap_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, CapPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨f,a⟩ := cap_demand_up w c false
  obtain ⟨g,b⟩ := cap_demand_up w c true
  refine ⟨Slim.select c f g,fun rev => ?_⟩
  rw [Slim.select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing

namespace SquareFold.Units.Arc
open SquareHP Middle
variable {w : Word} {c : ℕ} {rev : Bool} {s t R : Finset ℤ} {u : ℤ}

theorem Gap.shift_trial_up (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    let z := matrix s (reflect (-1) t)
    let k := 2*(count t:ℤ)-t.card
    ∃ f : Slim w, Slim.score c f < 34 →
      3*((s.card:ℤ)-count s) ≤ 34 →
      2*blockTarget 34 k + 2*(s.card-count s) - (marks s (reflect (-1) t)).card +
        (z.A+z.n) < count s →
      (R.card:ℤ) ≤ 2*(34-1)-t.card-(s.card-count s) := by
  intro z k
  by_cases size : 2*blockTarget 34 k + 2*((s.card:ℤ)-count s) -
      (marks s (reflect (-1) t)).card + (z.A+z.n) < count s
  case neg => exact ⟨Slim.blank w,fun _ _ a => (size a).elim⟩
  let n := (blockTarget 34 k).toNat
  have nk : (n:ℤ) = blockTarget 34 k := Int.toNat_of_nonneg (by
    have := cover t
    unfold blockTarget k
    omega)
  have hi : 34+k+2 ≤ 2*(n:ℤ) := by unfold blockTarget at nk; omega
  have np : 0 < n := by have := cover t; unfold k at hi; omega
  obtain ⟨v,a,vl,vr,ok⟩ := central_head s t u n (by
    have := pair_count s
    change _ + (z.A+z.n) < _
    omega)
  obtain ⟨b,m,e⟩ := cut (heads s) (u+1) (n := slot (heads s) (u+1) v+1)
    (by rw [card_heads]; omega)
  obtain ⟨p,i,q,o,ext⟩ := extremes ne v
  have nv : v ∉ t := Finset.disjoint_left.mp d (head_mem a)
  have nb : b ∉ t := Finset.disjoint_left.mp d (head_mem m)
  obtain ⟨f,one⟩ := (g.early_safe h m i t).weight_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',two⟩ := (g.late_safe h a o nv).weight_limit_up
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨Slim.select c f f',?_⟩
  intro low few _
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
  have x := one 34 k (by omega) (by omega) (by omega) (back_clip j nb p)
  have y := two 34 k (by omega) (by omega) (by omega) (front_clip j v q)
  have := omit_one a m e
  have := g.shift_outside h sub d a m e ok i o ext
  omega

end SquareFold.Units.Arc

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

theorem shift_price_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, ShiftPrice rev (arms w c).1 (arms w c).2 (Slim.score c f) := by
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
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).shift_trial_up (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      simp only [X_card,X_count] at g
      exact ⟨f,fun low few size r m =>
        (Int.ofNat_le.mpr (mx r m).2).trans (g low few size)⟩
    refine ⟨Slim.blank w,fun _ _ _ r m => ?_⟩
    have := mx r m
    omega
  refine ⟨Slim.blank w,fun _ _ _ r mr => ?_⟩
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
  rw [Finset.mem_sort] at m
  exact (ne ⟨_,(Finset.mem_filter.mp m).1⟩).elim

theorem shift_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, ShiftPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨a,i⟩ := shift_price_up w c false
  obtain ⟨b,j⟩ := shift_price_up w c true
  refine ⟨Slim.select c a b,?_⟩
  rw [Slim.select_score]
  intro rev
  cases rev
  · exact i.raise (le_max_left _ _)
  exact j.raise (le_max_right _ _)

end SquareFold.Units
