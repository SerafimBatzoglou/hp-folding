module

public import SquareFold.PriorityLimit

/-! Test the mixed constraint at the smaller, common bin cap. -/
@[expose] public section
namespace SquareFold.Middle

def priorityRow (m N L T b a J q : ℤ) : Bool :=
  let W := (T+1)/2
  let M := runCeiling m W (N-a) (L-b)
  let I := priorityI m M J q
  let D := depthBudget m (M+1) J q
  decide (D < q^2-3*q+18*I ∨ (7 ≤ q ∧ D < q^2+q+12*I)) ||
    (let H := min (q-I) (flagCap (priorityR m M J q))
     let t := -2*(v L T b a-8*q-2*(N-a))
     allBetween 0 H fun i =>
       decide (t < expense (N-a) (L-b) (2*b-L) i 0 ∧
               t < expense (N-a) (L-b) (2*b-L) i i))

def priorityTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide ((T+1)/2 ≤ m ∧ b < a) &&
      allBetween (max 0 ((v L T b a+7)/8)) (U/2) (priorityRow m N L T b a J))

variable {m N L W b a q I G : ℤ}

theorem priorityRow_excludes (h : Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (f : RunFlags N L (2*W-1) b a q I G) (lt : b < a)
    (pass : priorityRow m N L (2*W-1) b a (j m N L (2*W-1) b a) q = true) : False := by
  obtain ⟨i,z,lo,ord,hi,lim,e⟩ := f lt
  have bnd := h.available
  have upper := h.necessary
  have depth := h.depth
  simp only [priorityRow,show (2*W-1+1)/2=W by omega,depthBudget,Bool.or_eq_true,
    decide_eq_true_eq] at pass
  rcases pass with (w|⟨big,w⟩)|pass
  · have := h.half
    omega
  · have := h.linear big
    omega
  have top := of_decide_eq_true (between pass (lo.trans ord)
    (le_min (by omega) (tight_cap (by omega))))
  have := extremes lo ord top.1 top.2
  omega

theorem priority_excludes (h : W ≤ m → Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (f : RunFlags N L (2*W-1) b a q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (bound : v L (2*W-1) b a ≤ 8*q)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (pass : priorityTest m N L (2*W-1) b a = true) : False := by
  simp only [priorityTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with no|⟨⟨size,lt⟩,ok⟩
  · omega
  rw [show (2*W-1+1)/2=W by omega] at size
  have := (h size).low
  have := (h size).high
  exact priorityRow_excludes (h size) f lt (between ok (by omega) cap)

end SquareFold.Middle
