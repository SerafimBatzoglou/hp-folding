module

public import SquareFold.DrawingRoute

/-! The lower anchor exits on the two reserved rays. The upper
anchor rises on the other side of the shared column. A single
formula handles both pivot heights and, by reflection, the high
orientation change. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

def foot (t i : ℤ) : Site :=
  if i ≤ t then (-i,0)
  else if i ≤ 2*t then (i-2*t-1,1)
  else (-1,i-2*t+1)

variable {d e h t : ℤ} {g : ℕ} {J : Prop}

def riseLow (ht : 1 ≤ t) (hd : d = 2*t+h-1) (hh : 2 ≤ h) : Trail d where
  path := foot t
  len := by omega
  unique _ _ _ _ _ _ e := by
    unfold foot at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  step _ _ _ := by
    unfold foot
    split_ifs <;> simp only [Fan.adj_iff] <;> omega

theorem foot_start (ht : 1 ≤ t) : foot t 0 = (0,0) := by
  rw [foot,ite_eq_left (by omega),neg_zero]

theorem foot_end (ht : 1 ≤ t) (hd : d = 2*t+h-1) (hh : 2 ≤ h) :
    foot t d = (-1,h) := by
  rw [foot,ite_eq_right (by omega),ite_eq_right (by omega),show d-2*t+1=h by omega]

theorem foot_box (_ht : 1 ≤ t) (hd : d = 2*t+h-1) (hh : 2 ≤ h)
    {i : ℤ} (l : 0 ≤ i) (u : i ≤ d) :
    0 ≤ (foot t i).2 ∧ (foot t i).2 ≤ h ∧
    (i = 0 ∨ (foot t i).1 < 0) ∧ ((foot t i).2 = h → i=d) := by
  unfold foot
  split_ifs <;> dsimp only <;> omega

def upper (p : Arm e (h-1) False J) : Trail e where
  path i := (-(p.path i).1,1+(p.path i).2)
  len := p.span.le
  unique i j il iu jl ju eq := by
    simp only [Prod.mk.injEq] at eq
    exact p.unique i j il iu jl ju (Prod.ext (by omega) (by omega))
  step i l u := by
    have := p.step i l u
    rw [Fan.adj_iff] at this ⊢
    omega

def pivot (ht : 1 ≤ t) (hd : d = 2*t+h-1) (hh : 2 ≤ h)
    (p : Arm e (h-1) False J) (bg : flat g) (ray : east g → J) :
    Tile 6 g d e where
  a := riseLow ht hd hh
  b := upper p
  x := -1
  y := h
  startA := foot_start ht
  startB := by simp [upper,p.start,right]
  endA := by simp [riseLow,flat_left bg,offset,foot_end ht hd hh]
  endB := by
    simp only [upper,p.finish,flat_right bg,offset]
    exact Prod.ext (by dsimp) (by dsimp; omega)
  apart i j l u v w eq := by
    have a := foot_box ht hd hh l u
    have b := p.box j v w
    change foot t i = (-(p.path j).1,1+(p.path j).2) at eq
    rcases l.eq_or_lt with rfl|pos
    · rw [foot_start ht] at eq
      simp only [Prod.mk.injEq] at eq
      omega
    have : (foot t i).1 = -(p.path j).1 := congrArg Prod.fst eq
    omega
  inA i l u := by
    have := foot_box ht hd hh l.le u
    simp only [free,riseLow,↓reduceIte]
    omega
  inB i l u := by
    have := p.box i l.le u
    have b : (p.path i).2 ≠ 0 := fun eq => (p.bottom _ l u eq).1
    simp only [free,upper,↓reduceIte]
    omega
  outA i q l u b eq := by
    have a := foot_box ht hd hh l u
    have y : (foot t i).2 = h+q.2 := congrArg Prod.snd eq
    have x : (foot t i).1 = -1+q.1 := congrArg Prod.fst eq
    have w := (flat_free bg q).mp b
    have z : i=d := by omega
    rw [z,foot_end ht hd hh] at x
    dsimp only at x
    omega
  outB i q l u b eq := by
    have a := p.box i l u
    have y : 1+(p.path i).2 = h+q.2 := congrArg Prod.snd eq
    have x : -(p.path i).1 = -1+q.1 := congrArg Prod.fst eq
    have w := (flat_free bg q).mp b
    rcases u.eq_or_lt with rfl|lt
    · rw [p.finish] at x
      dsimp only at x
      omega
    have z : east g := by
      rcases w with _|⟨_,_|⟨z,_⟩⟩ <;> first | exact z | omega
    have := p.top i l lt (ray z)
    omega
  room q b := by
    have := above _ b
    simp only [free,offset,↓reduceIte]
    omega

end SquareFold.Drawing
