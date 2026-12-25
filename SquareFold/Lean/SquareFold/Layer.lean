module

public import SquareFold.Rise

/-! The two-arm interface between successive horizontal rungs. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

def reflect (p : Site) : Site := (1-p.1,p.2)

theorem reflect_twice (p : Site) : reflect (reflect p) = p := by
  apply Prod.ext <;> simp [reflect]

theorem reflect_inj : Function.Injective reflect :=
  Function.LeftInverse.injective reflect_twice

theorem reflect_step {p q : Site} (a : Adj p q) : Adj (reflect p) (reflect q) := by
  rw [Fan.adj_iff] at a ⊢
  simp only [reflect]
  omega

/-- The arm is viewed with its old rung at (0,0),(1,0). At the
upper boundary its endpoint can have moved horizontally by x.
An occupied outer ray rules out promising that ray to the next step. -/
structure Lane (d h x : ℤ) (F G : Prop) where
  path : ℤ → Site
  up : 0 < h
  span : 0 < d
  start : path 0 = (0,0)
  finish : path d = (x,h)
  unique : ∀ i j, 0 ≤ i → i ≤ d → 0 ≤ j → j ≤ d → path i = path j → i = j
  step : ∀ i, 0 ≤ i → i < d → Adj (path i) (path (i+1))
  band : ∀ i, 0 ≤ i → i ≤ d → 0 ≤ (path i).2 ∧ (path i).2 ≤ h
  bottom : ∀ i, 0 < i → i ≤ d → (path i).2 = 0 → F ∧ (path i).1 < 0
  top : ∀ i, 0 ≤ i → i < d → (path i).2 = h → ¬G ∧ (path i).1 < x

variable {d e h x : ℤ} {F G I J : Prop}

def Arm.lane (a : Arm d h F G) : Lane d h 0 F G where
  path := a.path
  up := a.up
  span := a.span
  start := a.start
  finish := a.finish
  unique := a.unique
  step := a.step
  band i l r := (a.box i l r).2
  bottom := a.bottom
  top := by
    intro i l r eq
    refine ⟨fun g => (a.top i l r g).ne eq,?_⟩
    have le := (a.box i l r.le).1
    by_contra bad
    have same : a.path i = a.path d := by
      rw [a.finish]
      exact Prod.ext (show (a.path i).1=0 by omega) eq
    exact r.ne (a.unique i d l r.le a.span.le le_rfl same)

/-- Place the second arm after reflection. The two functions include
their anchors and every intervening P. -/
structure Layer (d e h x : ℤ) (F I G J : Prop) where
  left : Lane d h x F G
  right : Lane e h (-x) I J
  apart : ∀ i j, 0 ≤ i → i ≤ d → 0 ≤ j → j ≤ e →
    left.path i ≠ reflect (right.path j)

def pair (a : Arm d h F G) (b : Arm e h I J) : Layer d e h 0 F I G J where
  left := a.lane
  right := b.lane
  apart i j il ir jl jr := by
    intro eq
    have le := (a.box i il ir).1
    have re := (b.box j jl jr).1
    have h₁ : (a.path i).1 = 1-(b.path j).1 := congrArg Prod.fst eq
    omega

namespace Layer
variable (r : Layer d e h x F I G J)

def rightPath (j : ℤ) := reflect (r.right.path j)

theorem right_start : r.rightPath 0 = (1,0) := by
  rw [rightPath,r.right.start]
  decide

theorem right_finish : r.rightPath e = (x+1,h) := by
  rw [rightPath,r.right.finish]
  apply Prod.ext <;> simp only [reflect]
  omega

theorem right_step (j : ℤ) (l : 0 ≤ j) (u : j < e) :
    Adj (r.rightPath j) (r.rightPath (j+1)) := reflect_step (r.right.step j l u)

theorem last_rung : Adj (r.left.path d) (r.rightPath e) := by
  rw [r.left.finish,r.right_finish]
  simp only [Fan.adj_iff]
  omega

theorem right_bottom (j : ℤ) (l : 0 < j) (u : j ≤ e) (y : (r.rightPath j).2 = 0) :
    I ∧ 1 < (r.rightPath j).1 := by
  obtain ⟨p,q⟩ := r.right.bottom j l u y
  exact ⟨p,show 1 < 1-(r.right.path j).1 by omega⟩

theorem right_top (j : ℤ) (l : 0 ≤ j) (u : j < e) (y : (r.rightPath j).2 = h) :
    ¬J ∧ x+1 < (r.rightPath j).1 := by
  obtain ⟨p,q⟩ := r.right.top j l u y
  exact ⟨p,show x+1 < 1-(r.right.path j).1 by omega⟩

end Layer
end SquareFold.Rung
