module

public import SquareFold.ClosePairWheel
public import SquareFold.CloseThreeRows
public import SquareFold.ClosePeaks

/-! Eliminate a pair of nines with a third center, and derive the
paired caps at the three critical populations. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V A B C : Finset ℤ} {n i j L : ℕ}
  {u : ℤ} {v : ℕ → ℤ}

set_option maxHeartbeats 1000000 in
theorem TestThree.fifteen {x y z i j : ℕ} (p : TestThree 12 x y z i (j-i) (15-j))
    (lo : 0 < i) (mid : i < j) (hi : j < 15) (cap : x ≤ 9)
    (l : y ≤ x) (r : z ≤ x) (a : x+y ≤ 17) (b : x+z ≤ 17) : x+y+z ≤ 20 := by
  obtain ⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,_,_,_⟩ := p
  simp only [min_def] at *
  grind (splits := 48) only

namespace Indexed

theorem no_nines (p : Indexed b U V u 15 v) (z : Low b 12)
    (big : 32 ≤ U.card) (a : Placed b U V A v 0) (c : Placed b U V B v i)
    (lo : 0 < i) (hi : i < 15) (x : 9 ≤ A.card) (y : 9 ≤ B.card) : False := by
  have w := p.wheel z (by decide) (by decide)
  have l := (p.peak z (by decide) (by decide) (by decide : 0 < 15) a.sub a.clear a.slot).reduce x
  have r := (p.peak z (by decide) (by decide) hi c.sub c.clear c.slot).reduce y
  have q := (p.two_test z a c lo hi).lower x y
  have pos1 := Finset.card_pos.mp (show 0 < A.card by omega)
  have pos2 := Finset.card_pos.mp (show 0 < B.card by omega)
  have inds : i = 3 ∨ i = 12 := by
    obtain ⟨_,_,_,_,_,_⟩ := q
    omega
  rcases inds with rfl|rfl
  · apply w.nines3 big l r
    intro j m k
    simp only [lap,show j+1 < 15 by omega,show j < 15 by omega,ite_true]
    obtain ⟨g,bound⟩ := p.filled (i := j) (by omega)
    by_contra! bad
    have good := Finset.card_pos.mp
      (show 0 < (core U (v j) (v (j+1))).card by omega)
    have := (p.three_slots z a c g lo (by omega) (by omega) pos1 pos2 good).first
    omega
  apply w.nines12 big l r
  intro j m k
  simp only [lap,show j+1 < 15 by omega,show j < 15 by omega,ite_true]
  obtain ⟨g,bound⟩ := p.filled (i := j) (by omega)
  by_contra! bad
  have good := Finset.card_pos.mp
    (show 0 < (core U (v j) (v (j+1))).card by omega)
  have := (p.three_slots z a g c (by omega) (by omega) hi pos1 good pos2).second
  omega

theorem peak16 (p : Indexed b U V u 16 v) (z : Low b 12)
    (big : 31 ≤ U.card) (a : Placed b U V A v 0) : A.card ≤ 8 :=
  (p.close_first z (by decide) (by decide) a.sub a.slot a.clear).h13_16_30
    (by rw [p.zero,p.total]; omega)

theorem peak15 (p : Indexed b U V u 15 v) (z : Low b 12)
    (big : 32 ≤ U.card) (a : Placed b U V A v 0) : A.card ≤ 9 :=
  (p.close_first z (by decide) (by decide) a.sub a.slot a.clear).h13_15_31
    (by rw [p.zero,p.total]; omega)

theorem eight_small (p : Indexed b U V u 16 v) (z : Low b 12)
    (big : 31 ≤ U.card) (a : Placed b U V A v 0) (c : Placed b U V B v i)
    (lo : 0 < i) (hi : i < 16) (x : 8 ≤ A.card) : B.card ≤ 3 := by
  by_contra! bad
  exact (p.wheel z (by decide) (by decide)).eight big lo hi
    ((p.peak z (by decide) (by decide) (by decide : 0 < 16) a.sub a.clear a.slot).reduce x)
    ((p.peak z (by decide) (by decide) hi c.sub c.clear c.slot).reduce bad)

theorem pair16 (p : Indexed b U V u 16 v) (z : Low b 12)
    (big : 31 ≤ U.card) (a : Placed b U V A v 0) (c : Placed b U V B v i)
    (lo : 0 < i) (hi : i < 16) (maxi : B.card ≤ A.card) :
    A.card + B.card ≤ 14 ∧ (32 ≤ U.card → A.card + B.card ≤ 13) := by
  have cap := p.peak16 z big a
  by_cases x : 8 ≤ A.card
  · have := p.eight_small z big a c lo hi x
    omega
  refine ⟨by omega,?_⟩
  intro high
  by_contra! bad
  have h : 7 ≤ A.card := by omega
  have k : 7 ≤ B.card := by omega
  have q := (p.two_test z a c lo hi).lower h k
  refine (p.wheel z (by decide) (by decide)).seven high ?_
    ((p.peak z (by decide) (by decide) (by decide : 0 < 16) a.sub a.clear a.slot).reduce h)
    ((p.peak z (by decide) (by decide) hi c.sub c.clear c.slot).reduce k)
  obtain ⟨_,_,_,_,_,_⟩ := q
  omega

theorem pair15 (p : Indexed b U V u 15 v) (z : Low b 12)
    (big : 32 ≤ U.card) (a : Placed b U V A v 0) (c : Placed b U V B v i)
    (lo : 0 < i) (hi : i < 15) (maxi : B.card ≤ A.card) :
    A.card + B.card ≤ 17 := by
  have cap := p.peak15 z big a
  by_contra! bad
  exact p.no_nines z big a c lo hi (by omega) (by omega)

end Indexed
end SquareFold.Swing.Arcs
