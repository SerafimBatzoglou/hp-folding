module

public import SquareFold.ShiftOutside

/-! Pair the prefix before the omitted head with the suffix starting
at its successor. Each side has enough units even at weight two. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP Middle
variable {w : Word} {c : ℕ} {rev : Bool} {s t R : Finset ℤ} {u : ℤ}

theorem Gap.shift_trial (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    let z := matrix s (reflect (-1) t)
    let k := 2*(count t:ℤ)-t.card
    ∃ f : Fold w, score c f < 34 →
      3*((s.card:ℤ)-count s) ≤ 34 →
      2*blockTarget 34 k + 2*(s.card-count s) - (marks s (reflect (-1) t)).card +
        (z.A+z.n) < count s →
      (R.card:ℤ) ≤ 2*(34-1)-t.card-(s.card-count s) := by
  intro z k
  by_cases size : 2*blockTarget 34 k + 2*((s.card:ℤ)-count s) -
      (marks s (reflect (-1) t)).card + (z.A+z.n) < count s
  case neg => exact ⟨line w,fun _ _ a => (size a).elim⟩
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
  obtain ⟨f,one⟩ := (g.early_safe h m i t).weight_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',two⟩ := (g.late_safe h a o nv).weight_limit
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨selectFold c f f',?_⟩
  intro low few _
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
  have x := one 34 k (by omega) (by omega) (by omega) (back_clip j nb p)
  have y := two 34 k (by omega) (by omega) (by omega) (front_clip j v q)
  have := omit_one a m e
  have := g.shift_outside h sub d a m e ok i o ext
  omega

end SquareFold.Units.Arc
