module

public import SquareFold.SitePartition

/-! Split by site count and regroup. The cut loses at most one
double, in addition to the single site at the shared boundary. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP Middle

variable {w : Word} {c : ℕ} {rev : Bool} {s t R : Finset ℤ} {u : ℤ}

theorem Gap.site_trial (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Fold w, ∀ W : ℤ, score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*(W+(2*(count t:ℤ)-t.card))+5 ≤ (count s:ℤ)+s.card →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s)+2 := by
  by_cases big : 3 ≤ weight s
  case neg =>
    refine ⟨line w,?_⟩
    intro W low _ size
    have := cover t
    unfold weight at big
    unfold score at low
    omega
  obtain ⟨z,m⟩ := ne
  obtain ⟨v,a,lateBig,earlyBig⟩ := site_bisect s z big
  unfold weight at lateBig earlyBig
  obtain ⟨p,i,q,b,e⟩ := extremes ⟨z,m⟩ v
  have n : v ∉ t := Finset.disjoint_left.mp d a
  obtain ⟨f,first⟩ := (g.rest_safe h a m i t).weight_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',second⟩ := (g.prior_safe h a m b n).weight_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨selectFold c f f',?_⟩
  intro W low few size
  rw [select_score] at low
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
