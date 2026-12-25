module

public import SquareFold.HalfBlock
public import SquareFold.ShiftOutside

/-! Choose both splits without knowing W. For the skipped head,
use the largest central margin guaranteed by the mark counts. -/
@[expose] public section
namespace SquareFold.Middle

def sixTarget (W k : ℤ) := (3*W+k+6)/6

end SquareFold.Middle

namespace SquareFold.Units.Arc
open SquareHP Middle
variable {w : Word} {c : ℕ} {rev : Bool} {s t R : Finset ℤ} {u : ℤ}

theorem Gap.six_trial (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Fold w, ∀ W : ℤ, score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*sixTarget W (2*(count t:ℤ)-t.card) ≤ count s →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s)+1 := by
  have pos : 0 < (heads s).card := Finset.card_pos.mpr ⟨_,g.head⟩
  obtain ⟨v,a,z⟩ := cut (heads s) (u+1) (n := (heads s).card/2) (by omega)
  obtain ⟨p,i,q,b,e⟩ := extremes ne v
  have n : v ∉ t := Finset.disjoint_left.mp d (head_mem a)
  obtain ⟨f,first⟩ := (g.early_safe h a i t).six_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',second⟩ := (g.late_safe h a b n).six_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨selectFold c f f',?_⟩
  intro W low few size
  rw [select_score] at low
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

theorem Gap.six_shift (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    let z := matrix s (reflect (-1) t)
    let k := 2*(count t:ℤ)-t.card
    ∃ f : Fold w, ∀ W : ℤ, score c f < W →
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
    refine ⟨line w,?_⟩
    intro W low _ ok
    unfold sixTarget at ok
    unfold gap at size
    unfold score at low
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
  obtain ⟨f,one⟩ := (g.early_safe h m i t).six_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',two⟩ := (g.late_safe h a o nv).six_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨selectFold c f f',?_⟩
  intro W low few okW
  have hi : 3*W+k+1 ≤ 6*(n:ℤ) := by
    unfold sixTarget at okW
    unfold gap at nk
    omega
  rw [select_score] at low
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
