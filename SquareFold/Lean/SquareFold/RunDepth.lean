module

public import SquareFold.RunConcentration

/-! Use the actual upper bounds on lengths in the insertion budget.
The estimate also applies when q is less than seven. -/
@[expose] public section
namespace SquareFold.Middle

structure Deep (m W J q I G : ℤ) : Prop extends RunBudget m W J q I G where
  half : q^2-3*q ≤ 2*G
  depth : 2*G+18*I ≤ 48*q-3*J-12*(m-W+1)

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)} {v m W : ℤ}

theorem Peaks.depth {rev : Bool} {r : ℤ}
    (h : Peaks rev s t v) (low : v < W) (hi : r ≤ 2*W-2)
    (ps : 0 < s.card) (pt : 0 < t.card)
    (x : r ≤ ((isolated s t).card:ℤ)) (y : r ≤ ((isolated t s).card:ℤ)) :
    3*r-2*(W-1) ≤ (runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ) := by
  have a := totalX rev s t pt
  have b := totalY rev s t ps
  by_cases small : r ≤ v
  · have := runs_min (lengthsX rev s t) (lengthsY rev s t)
    omega
  have vs : v < s.card := (lt_of_not_ge small).trans_le
    (x.trans (Int.ofNat_le.mpr (Finset.card_filter_le _ _)))
  have vt : v < t.card := (lt_of_not_ge small).trans_le
    (y.trans (Int.ofNat_le.mpr (Finset.card_filter_le _ _)))
  have l : Parts (lengthsX rev s t) v :=
    bins_parts fun i m => by have := h.1 i m; omega
  have k : Parts (lengthsY rev s t) v :=
    bins_parts fun i m => by have := h.2 i m; omega
  exact l.concentrated k low (by omega) (by omega) hi

theorem high_half (s t : Finset (Idx w)) :
    (most s t)^2-3*most s t ≤ 2*highCost s t := by
  have b (r : Bool) : (population s t r)^2-3*population s t r ≤ 2*cost s t r :=
    (matrix (X r s) (Y r t)).half
  unfold most highCost
  rcases max_choice (population s t false) (population s t true) with h|h
  · rw [h]
    have := b false
    omega
  rw [h]
  have := b true
  omega

theorem Comparison.depth_at {M : ℤ} (h : Comparison s t v) (d : Disjoint s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card)
    (pos : 0 ≤ M) (low : v < W) (size : m ≤ 2*M)
    (pk : Peaks (preferred s t) s t M) :
    Deep m (M+1) (j m s.card t.card (2*W-1) (units t) (units s))
      (most s t) (twiceCount s t) (highCost s t) := by
  have g := h.budget_with_cap d mp ms mt pos low pk
  refine ⟨g,high_half s t,?_⟩
  let p := h.products d (by omega) (by omega)
  have u := total_most s t
  have e : m-2*most s t+twiceCount s t ≤
      min ((isolated s t).card:ℤ) (isolated t s).card := by
    unfold twiceCount
    omega
  have z : 3*(m-2*most s t+twiceCount s t)-2*((M+1)-1) ≤ (runPairs p.xs p.ys:ℤ) :=
    pk.depth (by omega : M < M+1) (by have := g.high; have := g.low; omega)
      (by omega) (by omega) (le_min_iff.mp e).1 (le_min_iff.mp e).2
  have mono := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
    (show 0 ≤ (units s:ℤ)+units t by omega)
  have k : highCost s t + 2*(runPairs p.xs p.ys:ℤ) -
      (p.xs.length:ℤ)*p.ys.length ≤ K s t v := by
    have := p.marked false
    have := p.marked true
    unfold highCost
    omega
  have l := p.insert
  unfold K at k l
  unfold j
  linarith only [z,mono,u,k,l]

theorem Comparison.deep (h : Comparison s t v) (d : Disjoint s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card)
    (_pos : 0 ≤ v) (low : v < W) (size : m < 2*W-1)
    (pk : Peaks (preferred s t) s t v) :
    Deep m W (j m s.card t.card (2*W-1) (units t) (units s))
      (most s t) (twiceCount s t) (highCost s t) := by
  have g := h.depth_at (M := W-1) d mp ms mt (by omega) low (by omega)
    (pk.raise (by omega))
  rwa [show W-1+1=W by omega] at g

end SquareFold.Units
