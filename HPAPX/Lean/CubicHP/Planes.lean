module

public import CubicHP.ContactBudget

/-! Hydrophobic planes of a straight bar, with an arbitrary origin.
    This makes the coverage requirement independent of the assignment
    of physical sites to strand indices. -/
@[expose] public section
namespace CubicHP.Build
open Letter Spell

def planes (x : ℤ) : Word → Finset ℤ
  | [] => ∅
  | H::w => insert x (planes (x+1) w)
  | P::w => planes (x+1) w

theorem on_bar (x y : ℤ) (a : Rail) (w : Word) :
    (H,y,a) ∈ bar x a w ↔ y ∈ planes x w := by
  induction w generalizing x with
  | nil => simp [bar,planes]
  | cons l w ih => cases l <;> simp [bar,planes,ih]

theorem plane_extent {x y : ℤ} {w : Word} (h : y ∈ planes x w) :
    x ≤ y ∧ y < x+w.length :=
  (bar_member ((on_bar x y (0,0) w).mpr h)).2

theorem planes_card (x : ℤ) (w : Word) : (planes x w).card = hCount w := by
  induction w generalizing x with
  | nil => simp [planes,hCount,hs]
  | cons l w ih =>
    have out : x ∉ planes (x+1) w := fun m => (by have := plane_extent m; omega)
    cases l <;> simp [planes,h_cons,out,ih]

theorem planes_append (x : ℤ) (w v : Word) :
    planes x (w ++ v) = planes x w ∪ planes (x+w.length) v := by
  ext y
  simp only [← on_bar _ _ (0,0),bar_append,List.mem_append,Finset.mem_union]

def thick (x : ℤ) (w : Word) :=
  (planes x w).filter fun y => y-1 ∈ planes x w ∧ y+1 ∈ planes x w

def paired (x : ℤ) (w : Word) :=
  ∀ y ∈ planes x w, y-1 ∈ planes x w ∨ y+1 ∈ planes x w

theorem paired.append {x : ℤ} {w v : Word} (a : paired x w) (b : paired (x+w.length) v) :
    paired x (w ++ v) := by
  intro y h
  rw [planes_append,Finset.mem_union] at h
  rw [planes_append,Finset.mem_union,Finset.mem_union]
  rcases h with m|m
  · have := a y m
    tauto
  · have := b y m
    tauto

theorem thick_add (x : ℤ) (w v : Word) :
    (thick x w).card + (thick (x+w.length) v).card ≤ (thick x (w ++ v)).card := by
  have dis : Disjoint (thick x w) (thick (x+w.length) v) := by
    apply Finset.disjoint_left.mpr
    intro y a b
    have := plane_extent (Finset.mem_filter.mp a).1
    have := plane_extent (Finset.mem_filter.mp b).1
    omega
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro y m
  simp only [thick,planes_append,Finset.mem_filter,Finset.mem_union] at m ⊢
  tauto

end CubicHP.Build
