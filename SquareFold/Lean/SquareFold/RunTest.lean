module

public import SquareFold.RunLimits

/-! At fixed unit counts, test the whole possible interval of
larger directed populations. Test only the two endpoints of the
smaller flag count, as in the earlier flag comparison. -/
@[expose] public section
namespace SquareFold.Middle

def runRow (m N L T b a J q : ℤ) : Bool :=
  let W := (T+1)/2
  let H := min (q-forcedI m W J q) (flagCap (remaining m W J q))
  let threshold := -2*(v L T b a-8*q-2*(N-a))
  allBetween 0 H fun i =>
    decide (threshold < expense (N-a) (L-b) (2*b-L) i 0 ∧
            threshold < expense (N-a) (L-b) (2*b-L) i i)

def runTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide (b < a) &&
      allBetween (max 0 ((v L T b a+7)/8)) (U/2) (runRow m N L T b a J))

variable {m N L W b a q I G : ℤ}

theorem runRow_excludes (h : RunBudget m W (j m N L (2*W-1) b a) q I G)
    (f : RunFlags N L (2*W-1) b a q I G) (lt : b < a)
    (pass : runRow m N L (2*W-1) b a (j m N L (2*W-1) b a) q = true) : False := by
  obtain ⟨i,z,lo,ord,hi,lim,e⟩ := f lt
  have bnd := h.remains
  have upper := h.forced
  simp only [runRow,show (2*W-1+1)/2=W by omega] at pass
  have top := of_decide_eq_true (between pass (lo.trans ord)
    (le_min (by omega) (tight_cap (by omega))))
  have := extremes lo ord top.1 top.2
  omega

theorem run_excludes (h : RunBudget m W (j m N L (2*W-1) b a) q I G)
    (f : RunFlags N L (2*W-1) b a q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (bound : v L (2*W-1) b a ≤ 8*q)
    (pass : runTest m N L (2*W-1) b a = true) : False := by
  have := h.low
  have := h.high
  have cap := h.q_cap
  simp only [runTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with no|⟨lt,ok⟩
  · omega
  exact runRow_excludes h f lt (between ok (by omega) cap)

end SquareFold.Middle
