module

public import SquareFold.Loop

/-! Close the upper and lower ends of any nonempty stack. -/
@[expose] public section
namespace SquareFold.Rung.Layer
open SquareHP

variable {d e h x a c : ℤ} {F I G J : Prop} (p : Layer d e h x F I G J)

/-- The walk up the left arm, over the cap and down the right arm. -/
def archPath (c t : ℤ) : Site :=
  if t ≤ d then p.left.path t
  else if t < d+c then offset x h (arch c (t-d))
  else p.rightPath (d+c+e-t)

theorem arch_first (c : ℤ) : p.archPath c 0 = (0,0) := by
  rw [archPath,ite_eq_left p.left.span.le,p.left.start]

theorem arch_last (hc : 0 < c) : p.archPath c (d+c+e) = (1,0) := by
  have := p.right.span
  rw [archPath,ite_eq_right (by omega),ite_eq_right (by omega),sub_self,p.right_start]

theorem arch_left {i : ℤ} (c : ℤ) (l : i ≤ d) :
    p.archPath c i = p.left.path i := ite_eq_left l

theorem arch_right {i : ℤ} (hc : 0 < c) (l : d+c ≤ i) :
    p.archPath c i = p.rightPath (d+c+e-i) := by
  rw [archPath,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem arch_middle {i : ℤ} (hc : 0 < c) (l : d ≤ i) (r : i ≤ d+c) :
    p.archPath c i = offset x h (arch c (i-d)) := by
  by_cases u : i=d
  · subst i
    rw [p.arch_left _ le_rfl,p.left.finish,sub_self,arch_start hc]
    simp [offset]
  by_cases v : i=d+c
  · subst i
    rw [p.arch_right hc le_rfl,show d+c+e-(d+c)=e by omega,p.right_finish,
      show d+c-d=c by omega,arch_finish hc]
    simp [offset]
  rw [archPath,ite_eq_right (by omega),ite_eq_left (by omega)]

theorem arch_unit (hc : 0 < c) (oc : c%2=1) {i : ℤ} (l : 0 ≤ i) (r : i < d+c+e) :
    Adj (p.archPath c i) (p.archPath c (i+1)) := by
  by_cases u : i<d
  · rw [p.arch_left c u.le,p.arch_left c (by omega)]
    exact p.left.step i l u
  by_cases v : i<d+c
  · rw [p.arch_middle hc (by omega) v.le,p.arch_middle hc (by omega) (by omega),
      show i+1-d=i-d+1 by omega]
    exact offset_adj _ _ (arch_step oc _)
  rw [p.arch_right hc (by omega),p.arch_right hc (by omega),
      show d+c+e-i=d+c+e-(i+1)+1 by omega]
  exact adj_symm (p.right_step _ (by omega) (by omega))

theorem arch_lower {i : ℤ} (l : 0 ≤ i) (r : i ≤ d+c+e) :
    0 ≤ (p.archPath c i).2 := by
  unfold archPath
  split
  · exact (p.left.band i l ‹_›).1
  split
  · have := arch_high (i := i-d) (c := c) (by omega) (by omega)
    have := p.left.up
    simp only [offset]
    omega
  exact (p.right.band _ (by omega) (by omega)).1

theorem above_iff (hc : 0 < c) {i : ℤ} (l : 0 ≤ i) (r : i ≤ d+c+e) :
    h < (p.archPath c i).2 ↔ d < i ∧ i < d+c := by
  by_cases u : i ≤ d
  · rw [p.arch_left c u]
    have := p.left.band i l u
    omega
  by_cases v : d+c ≤ i
  · rw [p.arch_right hc v]
    have hz : (p.rightPath (d+c+e-i)).2 ≤ h :=
      (p.right.band _ (by omega) (by omega)).2
    omega
  rw [p.arch_middle hc (by omega) (by omega)]
  have := arch_high (i := i-d) (c := c) (by omega) (by omega)
  simp only [offset]
  omega

theorem arch_unique (hc : 0 < c) {i j : ℤ} (il : 0 ≤ i) (ir : i ≤ d+c+e)
    (jl : 0 ≤ j) (jr : j ≤ d+c+e)
    (eq : p.archPath c i = p.archPath c j) : i=j := by
  have both : (d < i ∧ i < d+c) ↔ (d < j ∧ j < d+c) := by
    rw [← p.above_iff hc il ir,← p.above_iff hc jl jr,eq]
  by_cases u : d < i ∧ i < d+c
  · obtain ⟨a,b⟩ := both.mp u
    rw [p.arch_middle hc u.1.le u.2.le,p.arch_middle hc a.le b.le] at eq
    have := arch_inj c (offset_inj x h eq)
    omega
  by_cases l : i ≤ d
  · rw [p.arch_left c l] at eq
    by_cases m : j ≤ d
    · rw [p.arch_left c m] at eq
      exact p.left.unique i j il l jl m eq
    rw [p.arch_right hc (by omega)] at eq
    exact False.elim (p.apart i (d+c+e-j) il l (by omega) (by omega) eq)
  rw [p.arch_right hc (by omega)] at eq
  by_cases m : j ≤ d
  · rw [p.arch_left c m] at eq
    exact False.elim (p.apart j (d+c+e-i) jl m (by omega) (by omega) eq.symm)
  rw [p.arch_right hc (by omega)] at eq
  have := p.right.unique (d+c+e-i) (d+c+e-j)
    (by omega) (by omega) (by omega) (by omega) (reflect_inj eq)
  omega

/-- The exterior cap runs from the old right endpoint back to the
old left endpoint below the original rung. -/
def closedPath (a c i : ℤ) : Site :=
  if i ≤ d+c+e then p.archPath c i else down (arch a (d+c+e+a-i))

theorem closed_inside (a : ℤ) {i : ℤ} (u : i ≤ d+c+e) :
    p.closedPath a c i = p.archPath c i := ite_eq_left u

theorem closed_outside (ha : 0 < a) (hc : 0 < c) {i : ℤ} (u : d+c+e ≤ i) :
    p.closedPath a c i = down (arch a (d+c+e+a-i)) := by
  by_cases t : i=d+c+e
  · subst i
    rw [p.closed_inside a le_rfl,p.arch_last hc,show d+c+e+a-(d+c+e)=a by omega,
      arch_finish ha]
    simp [down]
  exact ite_eq_right (by omega)

theorem outside_neg (ha : 0 < a) (hc : 0 < c) {i : ℤ} (u : d+c+e < i)
    (v : i < d+c+e+a) : (p.closedPath a c i).2 < 0 := by
  rw [p.closed_outside ha hc u.le]
  exact neg_lt_zero.mpr (arch_high (by omega) (by omega))

def close (ha : 0 < a) (hc : 0 < c) (oa : a%2=1) (oc : c%2=1) :
    Loop (d+c+e+a) where
  path := p.closedPath a c
  positive := by have := p.left.span; have := p.right.span; omega
  end_start := by
    have := p.left.span
    have := p.right.span
    rw [p.closed_outside ha hc (by omega),sub_self,arch_start ha,
      p.closed_inside a (by omega),p.arch_first]
    simp [down]
  unique := by
    intro i j il ir jl jr eq
    by_cases u : i ≤ d+c+e
    · rw [p.closed_inside a u] at eq
      by_cases v : j ≤ d+c+e
      · rw [p.closed_inside a v] at eq
        exact p.arch_unique hc il u jl v eq
      have pos := p.arch_lower il u
      rw [eq] at pos
      exact False.elim ((p.outside_neg ha hc (by omega) jr).not_ge pos)
    by_cases v : j ≤ d+c+e
    · rw [p.closed_inside a v] at eq
      have pos := p.arch_lower jl v
      rw [← eq] at pos
      exact False.elim ((p.outside_neg ha hc (by omega) ir).not_ge pos)
    rw [p.closed_outside ha hc (by omega),p.closed_outside ha hc (by omega)] at eq
    have := arch_inj a (down_inj eq)
    omega
  step := by
    intro i il ir
    by_cases u : i < d+c+e
    · rw [p.closed_inside a u.le,p.closed_inside a (by omega)]
      exact p.arch_unit hc oc il u
    rw [p.closed_outside ha hc (by omega),p.closed_outside ha hc (by omega),
      show d+c+e+a-i=d+c+e+a-(i+1)+1 by omega]
    exact down_adj (adj_symm (arch_step oa _))

theorem left_preserved (a : ℤ) (hc : 0 < c) {i : ℤ} (hi : i ≤ d) :
    p.closedPath a c i = p.left.path i := by
  have := p.right.span
  rw [p.closed_inside a (by omega),p.arch_left c hi]

theorem right_preserved (a : ℤ) (hc : 0 < c) {i : ℤ} (il : 0 ≤ i) (ir : i ≤ e) :
    p.closedPath a c (d+c+e-i) = p.rightPath i := by
  rw [p.closed_inside a (by omega),p.arch_right hc (by omega),
    show d+c+e-(d+c+e-i)=i by omega]

/-- Starting at an arbitrary index of the padded circle, draw this
stack with the two specified odd caps and return a fold of the word. -/
def toFold (w : Word) (s : ℤ) (ha : 0 < a) (hc : 0 < c)
    (oa : a%2=1) (oc : c%2=1) (room : (w.length:ℤ) ≤ d+c+e+a)
    (start : 0 ≤ s) (stop : s < d+c+e+a) : Fold w :=
  (p.close ha hc oa oc).restrict w room start stop

end SquareFold.Rung.Layer
