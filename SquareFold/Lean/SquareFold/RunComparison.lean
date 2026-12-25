module

public import SquareFold.RunBudget

/-! Derive the two credit budgets for the preferred insertion
reading, using its actual run sizes and actual isolated counts. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large

variable {w : Word} {s t : Finset (Idx w)} {v m W : ℤ}

theorem Comparison.budget_with_cap {M : ℤ} (h : Comparison s t v) (d : Disjoint s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card)
    (pos : 0 ≤ M) (low : v < W) (pk : Peaks (preferred s t) s t M) :
    RunBudget m (M+1) (j m s.card t.card (2*W-1) (units t) (units s))
      (most s t) (twiceCount s t) (highCost s t) := by
  let p := h.products d (by omega) (by omega)
  let J := j m s.card t.card (2*W-1) (units t) (units s)
  have m0 := total_most s t
  have k : K s t v ≤ 4*most s t+2*m-J := by
    have e := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
      (show 0 ≤ (units s:ℤ)+units t by omega)
    unfold K J j
    linarith only [e,m0]
  have high : highCost s t + 2*(runPairs p.xs p.ys:ℤ) -
      (p.xs.length:ℤ)*p.ys.length ≤ K s t v := by
    have := p.marked false
    have := p.marked true
    unfold highCost
    omega
  have e : m-2*most s t+twiceCount s t ≤
      min ((isolated s t).card:ℤ) (isolated t s).card := by
    unfold twiceCount
    omega
  obtain ⟨a,b,c⟩ := most_bounds s t
  refine ⟨twice_low _ _,a,?_,?_,b,c⟩
  · have z : m-2*most s t+twiceCount s t ≤ (runPairs p.xs p.ys:ℤ) := by
      have := p.totalX
      have := p.totalY
      have := runs_min p.xs p.ys
      omega
    have f := p.insert
    change _ ≤ 24*most s t-3*J
    linarith only [f,high,z,k]
  intro le
  have r : 2*min ((isolated s t).card:ℤ) (isolated t s).card +
      (p.xs.length:ℤ)*p.ys.length ≤ 2*(runPairs p.xs p.ys:ℤ) :=
    pk.partition pos (by omega) (by omega)
  change _ ≤ 16*most s t-2*J
  omega

theorem Comparison.budget (h : Comparison s t v) (d : Disjoint s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card)
    (pos : 0 ≤ v) (low : v < W) (pk : Peaks (preferred s t) s t v) :
    RunBudget m W (j m s.card t.card (2*W-1) (units t) (units s))
      (most s t) (twiceCount s t) (highCost s t) := by
  have g := h.budget_with_cap d mp ms mt pos low pk
  exact ⟨g.low,g.high,g.ordinary,fun x => g.several (by omega),g.linear,g.mixed⟩

end SquareFold.Units
