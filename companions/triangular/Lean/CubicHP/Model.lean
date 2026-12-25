module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Tactic.Abel

/-! Unrestricted nearest-neighbor walks and the exact binary HP score. -/
@[expose] public section
namespace CubicHP

inductive Letter where
  | H | P
  deriving DecidableEq, Repr

open Letter

abbrev Word := List Letter
abbrev Idx (w : Word) := Fin w.length
abbrev Site := ℤ × ℤ × ℤ

def dirs : Finset Site :=
  {(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)}

theorem six : dirs.card = 6 := by decide
theorem dir_neg {u : Site} (h : u ∈ dirs) : -u ∈ dirs := by
  exact (show ∀ v ∈ dirs, -v ∈ dirs by decide) u h

theorem dir_ne_neg {u : Site} (h : u ∈ dirs) : u ≠ -u := by
  exact (show ∀ v ∈ dirs, v ≠ -v by decide) u h

abbrev Adj (x y : Site) := y - x ∈ dirs

theorem adj_symm {x y : Site} (h : Adj x y) : Adj y x := by
  simpa only [neg_sub] using dir_neg h

theorem adj_add {u : Site} (hu : u ∈ dirs) (x : Site) : Adj x (x+u) := by
  simpa only [Adj, add_sub_cancel_left] using hu

def star (x : Site) := dirs.image (x + ·)

theorem card_star (x : Site) : (star x).card = 6 := by
  rw [star, Finset.card_image_of_injective _ (add_right_injective x), six]

@[simp] theorem mem_star {x y : Site} : y ∈ star x ↔ Adj x y := by
  simp only [star, Finset.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact adj_add hu _
  · exact fun h => ⟨y-x,h,add_sub_cancel _ _⟩

/-- No distinguished origin, directions or endpoints. -/
structure Fold (w : Word) where
  pos : Idx w → Site
  unique : Function.Injective pos
  step : ∀ i j, i.val + 1 = j.val → Adj (pos i) (pos j)

def hs (w : Word) := Finset.univ.filter fun i : Idx w => w.get i = H

variable {w : Word} {i j : Idx w}

@[simp] theorem mem_hs : i ∈ hs w ↔ w.get i = H := by simp [hs]

abbrev Along (i j : Idx w) := i.val+1 = j.val ∨ j.val+1 = i.val

theorem along_symm (h : Along i j) : Along j i := h.symm

/-- The condition on the word that both free ends (if any) are P. -/
def Capped (w : Word) :=
  ∀ i ∈ hs w, 0 < i.val ∧ i.val+1 < w.length

/-- A P can have at most one H neighbor along the word. -/
def PrivateP (w : Word) :=
  ∀ p : Idx w, w.get p = P → ∀ i ∈ hs w, ∀ j ∈ hs w, Along i p → Along j p → i = j

namespace Fold
variable (f : Fold w)

theorem adj_of_along (a : Along i j) : Adj (f.pos i) (f.pos j) := by
  rcases a with a|a
  · exact f.step _ _ a
  · exact adj_symm (f.step _ _ a)

/-- Sum over smaller indices, with the larger index at least two steps away. -/
def score : ℕ :=
  ∑ i ∈ hs w, ((hs w).filter fun j => i.val+1 < j.val ∧ Adj (f.pos i) (f.pos j)).card

def mates (i : Idx w) :=
  (hs w).filter fun j => ¬ Along i j ∧ Adj (f.pos i) (f.pos j)

@[simp] theorem mem_mates :
    j ∈ f.mates i ↔ j ∈ hs w ∧ ¬ Along i j ∧ Adj (f.pos i) (f.pos j) :=
  Finset.mem_filter

theorem sum_mates : ∑ i ∈ hs w, (f.mates i).card = 2*f.score := by
  let s (i j : Idx w) := if i.val+1 < j.val ∧ Adj (f.pos i) (f.pos j) then 1 else (0 : ℕ)
  have pair (i : Idx w) : (f.mates i).card =
      (∑ j ∈ hs w, s i j) + ∑ j ∈ hs w, s j i := by
    have one (u : Finset (Idx w)) : u.card = ∑ _ ∈ u, (1 : ℕ) := by simp
    rw [← Finset.sum_add_distrib, one, mates, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have sym : Adj (f.pos j) (f.pos i) ↔ Adj (f.pos i) (f.pos j) := ⟨adj_symm,adj_symm⟩
    by_cases a : Adj (f.pos i) (f.pos j)
    · have ne : i.val ≠ j.val := by
        intro eq
        have ij := Fin.ext eq
        subst j
        simp only [Adj, sub_self] at a
        exact (by decide : (0 : Site) ∉ dirs) a
      simp only [s, Along, sym, a, and_true]
      split_ifs <;> omega
    · simp [s, sym, a]
  have forward : (∑ i ∈ hs w, ∑ j ∈ hs w, s i j) = f.score := by
    unfold score
    apply Finset.sum_congr rfl
    intro i _
    simp [s, ← Finset.sum_filter]
  simp_rw [pair]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := hs w) (t := hs w) (f := fun i j => s j i),
    forward, two_mul]

end Fold
end CubicHP
