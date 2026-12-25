module

public import SquareFold.WeightCut
public import SquareFold.Retained

/-! A block with b units and d doubles has weight 2b+d. Its own
doubles help even when the outside Y inventory has at least b units. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP Middle

variable {w : Word} {c : ℕ} {rev : Bool} {s t R : Finset ℤ} {u : ℤ}

theorem Safe.weight_limit (ok : Safe s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Fold w, ∀ W k : ℤ, score c f < W → 3*((s.card:ℤ)-count s) ≤ W →
      W+k+2 ≤ (count s:ℤ)+s.card →
      2*(count t:ℤ)-t.card ≤ k+2 → (t.card:ℤ)+(s.card-count s) ≤ W-1 := by
  obtain ⟨A,a,rfl⟩ := indices l
  obtain ⟨B,b,rfl⟩ := indices r
  have no : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j := by
    intro i m j n edge
    have := ok.free _ (Finset.mem_image_of_mem _ m) _ (Finset.mem_image_of_mem _ n)
    have := signed_bond rev edge
    omega
  obtain ⟨f,earned⟩ := block_witness a b (rev := rev) ok.ordered no
  refine ⟨f,?_⟩
  simp only [X_card,X_count]
  intro W k low few enough singles
  have bound := earned.trans_lt low
  unfold blockValue at bound
  dsimp only at bound
  have := limits A
  have := limits B
  omega

theorem Gap.weight_trial (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Fold w, ∀ W : ℤ, score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*(W+(2*(count t:ℤ)-t.card)+3) ≤ (count s:ℤ)+s.card →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s)+1 := by
  by_cases big : 4 ≤ count s + s.card
  case neg =>
    refine ⟨line w,?_⟩
    intro W low _ size
    have := cover t
    unfold score at low
    omega
  obtain ⟨v,a,lateBig,earlyBig⟩ := weighted_cut s u big
  obtain ⟨p,i,q,b,e⟩ := extremes ne v
  have n : v ∉ t := Finset.disjoint_left.mp d (head_mem a)
  obtain ⟨f,first⟩ := (g.early_safe h a i t).weight_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',second⟩ := (g.late_safe h a b n).weight_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨selectFold c f f',?_⟩
  intro W low few size
  rw [select_score] at low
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
