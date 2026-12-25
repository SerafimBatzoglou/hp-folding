module

public import CubicHP.ArmScore

/-! The four diagonal tracks, with one half-open region for each marker
on each arm. The upper turns and lower links use separate open regions.
All sites in this file are points of the actual simple cubic lattice. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Arm

def X (p : Site) := p.1
def Y (p : Site) := p.2.1
def Z (p : Site) := p.2.2

def top (n : ℕ) := n/2-1
def row (n i : ℕ) := if i ≤ top n then i else n-1-i

def flip (n : ℕ) (b : Bool) (i : ℕ) := if i ≤ top n then b else !b

def exchange (f : Bool) (p : Site) : Site :=
  if f then (Y p + 1,X p,Z p) else p

def center (n : ℕ) (b : Bool) (i : ℕ) : Site :=
  exchange (flip n b i) (row n i,row n i,if i ≤ top n then 0 else 1)

def Outer (n i : ℕ) (p : Site) :=
  if i ≤ top n then Z p ≤ 0 else 1 ≤ Z p

/-- The private ray from the center and the private ray at its corner.
The last marker of a track owns only its center ray. -/
def Private (n i : ℕ) (p : Site) :=
  Outer n i p ∧
    ((X p = row n i ∧ Y p = row n i) ∨
     (X p + 1 = Y p ∧
      ((i < top n ∧ X p = i) ∨ (top n < i ∧ i+1 < n ∧ Y p = row n i))))

/-- The lower end of the four consecutive x+y values available to
the exterior. Apply the displacement before reversing the track. -/
def start (n : ℕ) (xs ys : Tags) (i : ℕ) : ℤ :=
  if i ≤ top n then 2*(Shift.lane n xs ys i : ℤ)
  else 2*((n:ℤ) - 2 - (Shift.lane n xs ys i : ℤ))

structure Exterior (n : ℕ) (xs ys : Tags) (i : ℕ) (p : Site) : Prop where
  active : (Shift.keep n xs ys i).active
  deep : X p + 2 ≤ Y p
  left : X p < top n
  right : 1 ≤ Y p
  low : start n xs ys i ≤ X p + Y p
  high : X p + Y p ≤ start n xs ys i + 3
  layer : (Shift.keep n xs ys i).two ∨ Outer n i p

def Region (n : ℕ) (xs ys : Tags) (i : ℕ) (p : Site) :=
  Private n i p ∨ Exterior n xs ys i p

def Slot (n : ℕ) (b : Bool) (xs ys : Tags) (i : ℕ) (p : Site) :=
  ∃ u, Region n xs ys i u ∧ exchange (flip n b i) u = p

def Upper (n : ℕ) (p : Site) :=
  ((top n : ℤ) < Y p ∧ (top n : ℤ) ≤ X p) ∨
    ((top n : ℤ)+1 < X p ∧ (top n : ℤ) ≤ Y p)

def Lower (p : Site) := Y p < 0 ∧ 0 ≤ X p ∧ X p ≤ 1

variable {n i j : ℕ} {xs ys : Tags} {p q : Site} {b c : Bool}

theorem exchange_inj (f : Bool) : Function.Injective (exchange f) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  cases f <;> simp [exchange,X,Y,Z]
  omega

theorem Region.diagonal (h : Region n xs ys i p) : X p ≤ Y p := by
  rcases h with h|h
  · obtain ⟨_,h⟩ := h; omega
  have := h.deep
  omega

theorem Region.exclusive {us vs : Tags} (x : Region n xs ys i p) (y : Region n us vs j q)
    (e : exchange b p = exchange c q) : b = c ∧ p = q := by
  have a := x.diagonal
  have d := y.diagonal
  have u := congrArg X e
  have v := congrArg Y e
  have f : b = c := by
    cases b <;> cases c <;> simp only [exchange,X,Y,Z,Bool.false_eq_true,↓reduceIte] at * <;> omega
  subst c
  exact ⟨rfl,exchange_inj b e⟩

theorem Slot.center_mem (n : ℕ) (b : Bool) (xs ys : Tags) (i : ℕ) :
    Slot n b xs ys i (center n b i) := by
  refine ⟨_,.inl ⟨?_,.inl ⟨rfl,rfl⟩⟩,rfl⟩
  simp only [Outer,Z]
  split <;> omega

theorem Private.bounds (h : Private n i p) (a : i < n) (e : n%2 = 0) :
    0 ≤ X p ∧ X p ≤ top n ∧ 0 ≤ Y p ∧ Y p ≤ top n := by
  obtain ⟨_,d⟩ := h
  unfold row top at *
  split_ifs at * <;> omega

theorem Slot.not_upper (h : Slot n b xs ys i p) (a : i < n) (e : n%2 = 0) :
    ¬ Upper n p := by
  obtain ⟨u,f,rfl⟩ := h
  rcases f with g|g
  · have := g.bounds a e
    cases z : flip n b i <;> simp [Upper,exchange,X,Y] at * <;> omega
  have := g.left
  cases z : flip n b i <;> simp [Upper,exchange,X,Y] at * <;> omega

theorem Slot.not_lower (h : Slot n b xs ys i p) (a : i < n) (e : n%2 = 0) :
    ¬ Lower p := by
  obtain ⟨u,f,rfl⟩ := h
  rcases f with g|g
  · have := g.bounds a e
    cases z : flip n b i <;> simp [Lower,exchange,X,Y] at * <;> omega
  have := g.right
  cases z : flip n b i <;> simp [Lower,exchange,X,Y] at * <;> omega

theorem Private.unique (x : Private n i p) (y : Private n j p)
    (a : i < n) (d : j < n) : i = j := by
  unfold Private Outer row at *
  split_ifs at * <;> omega

theorem Private.shallow (x : Private n i p) : Y p ≤ X p + 1 := by
  have := x.2
  omega

theorem Exterior.same (a : Clipped n xs) (x : Exterior n xs ys i p) (y : Exterior n xs ys j p)
    (f : i ≤ top n ↔ j ≤ top n) : i = j := by
  have u := x.low
  have v := x.high
  have w := y.low
  have z := y.high
  unfold start at u v w z
  by_contra! ne
  have s : Shift.lane n xs ys i+2 ≤ Shift.lane n xs ys j ∨
      Shift.lane n xs ys j+2 ≤ Shift.lane n xs ys i :=
    (lt_or_gt_of_ne ne).imp (Shift.same a x.active y.active) (Shift.same a y.active x.active)
  split_ifs at * <;> omega

theorem Exterior.across (a : Clipped n xs) (d : Clipped n ys)
    (x : Exterior n xs ys i p) (y : Exterior n ys xs j p)
    (f : i ≤ top n ↔ top n < j) : False := by
  have u := x.low
  have v := x.high
  have w := y.low
  have z := y.high
  have near : n ≤ Shift.lane n xs ys i+Shift.lane n ys xs j+3 ∧
      Shift.lane n xs ys i+Shift.lane n ys xs j+1 ≤ n := by
    unfold start at u v w z
    split_ifs at * <;> omega
  rcases x.layer with h|h
  · have := Shift.opposite a d h y.active
    omega
  rcases y.layer with k|k
  · have := Shift.opposite d a k x.active
    omega
  unfold Outer at h k
  split_ifs at * <;> omega

theorem Slot.same (a : Clipped n xs) (x : Slot n b xs ys i p) (y : Slot n b xs ys j p)
    (u : i < n) (v : j < n) : i = j := by
  obtain ⟨q,g,rfl⟩ := x
  obtain ⟨r,h,e⟩ := y
  obtain ⟨eq,rfl⟩ := h.exclusive g e
  have f : i ≤ top n ↔ j ≤ top n := by
    unfold flip at eq
    cases b <;> split_ifs at eq <;> simp at eq <;> omega
  rcases g with g|g <;> rcases h with h|h
  · exact g.unique h u v
  · have := g.shallow; have := h.deep; omega
  · have := h.shallow; have := g.deep; omega
  exact g.same a h f

theorem Slot.across (a : Clipped n xs) (d : Clipped n ys)
    (x : Slot n false xs ys i p) (y : Slot n true ys xs j p)
    (u : i < n) (v : j < n) : False := by
  obtain ⟨q,g,rfl⟩ := x
  obtain ⟨r,h,e⟩ := y
  obtain ⟨eq,rfl⟩ := h.exclusive g e
  have f : i ≤ top n ↔ top n < j := by
    unfold flip at eq
    split_ifs at eq <;> simp at eq <;> omega
  rcases g with g|g <;> rcases h with h|h
  · have := g.unique h u v; omega
  · have := g.shallow; have := h.deep; omega
  · have := h.shallow; have := g.deep; omega
  exact Exterior.across a d g h f

end CubicHP.Ratio.Weave
