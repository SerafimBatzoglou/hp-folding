module

public import SquareFold.RowOutput
public import SquareFold.Tiny

/-! Horizontal cut bounds from vertical edge columns. The cut may
use a different set of columns at each height. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP

variable {w : Word} {K L : ℕ} {f : Fold w} {q : Idx w → Site}

def Cross (y : ℤ) (p q : Site) := ¬(p.2 < y ↔ q.2 < y)

theorem Cross.swap {y : ℤ} {p q : Site} (h : Cross y p q) : Cross y q p :=
  fun e => h e.symm

theorem Cross.step {y : ℤ} {p q : Site} (h : Cross y p q) (a : Adj p q) :
    p.1 = q.1 ∧ (q.2 = y ∨ q.2 = y-1) ∧ p.2 ≠ q.2 := by
  rw [Fan.adj_iff] at a
  unfold Cross at h
  omega

theorem Thin.grow (t : Thin q K) (h : K ≤ L) : Thin q L := by
  intro y
  obtain ⟨s,b,c⟩ := t y
  exact ⟨s,b.trans h,c⟩

theorem thin_of_columns (f : Fold w)
    (a : ∀ y, ∃ s : Finset ℤ, s.card ≤ K ∧
      ∀ i j : Idx w, i.val+1 = j.val → Cross y (f.pos i) (f.pos j) → (f.pos i).1 ∈ s) :
    Thin f.pos (K*2) := by
  intro y
  obtain ⟨s,b,c⟩ := a y
  let points := s ×ˢ ({y,y-1} : Finset ℤ)
  let t := Finset.univ.filter fun i : Idx w => f.pos i ∈ points
  have size : t.card ≤ points.card := by
    have h : t.image f.pos ⊆ points := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hi).2
    rw [← Finset.card_image_of_injective t f.unique]
    exact Finset.card_le_card h
  refine ⟨t,size.trans ?_,?_⟩
  · have small : ({y,y-1} : Finset ℤ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    rw [Finset.card_product]
    exact Nat.mul_le_mul b small
  intro i j e out
  by_contra bad
  have h : Cross y (f.pos i) (f.pos j) := bad
  obtain ⟨eq,r,_⟩ := h.step (f.step i j e)
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨eq ▸ c i j e h,by simpa using r⟩⟩)

theorem Thin.better {g : Fold w} (a : Thin f.pos K) (b : Thin g.pos K) :
    Thin (Fan.better f g).pos K := by
  unfold Fan.better
  split
  · exact b
  exact a

theorem Thin.sweep {d : ℕ → Fold w} (h : ∀ i, Thin (d i).pos K) (n : ℕ) :
    Thin (Fan.sweep d n).pos K := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact ih.better (h _)

end SquareFold.Sweep
