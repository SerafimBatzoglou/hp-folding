module

public import SquareFold.DrawingStart

/-! From a horizontal link to a vertical edge. Leave one arm
fixed while extending its partner by any positive even distance. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

variable {f : ℕ} {r R : ℤ}

def stay (p : Site) : Trail 0 where
  path _ := p
  len := le_rfl
  unique _ _ _ _ _ _ _ := by omega
  step _ _ _ := by omega

def hook (r i : ℤ) : Site := if 2*i < r then (1+i,0) else (r-i,1)

def reach (hr : 2 ≤ r) (ev : r%2=0) : Trail r where
  path := hook r
  len := by omega
  unique i j _ _ _ _ h := by
    unfold hook at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  step i _ _ := by
    unfold hook
    split_ifs <;> simp only [Fan.adj_iff] <;> omega

theorem hook_start (hr : 2 ≤ r) : hook r 0 = (1,0) := by
  rw [hook,ite_eq_left (by omega),add_zero]

theorem hook_end (hr : 2 ≤ r) : hook r r = (0,1) := by
  rw [hook,ite_eq_right (by omega),sub_self]

theorem hook_box {i : ℤ} (l : 0 ≤ i) (u : i ≤ r) :
    0 ≤ (hook r i).1 ∧ (hook r i).2 ≤ 1 ∧ hook r i ≠ (0,0) := by
  unfold hook
  split <;> simp <;> omega

def turn (hf : flat f) (w : west f) (eastRay : r ≠ 2 → east f)
    (hr : 2 ≤ r) (ev : r%2=0) : Tile f 6 0 r where
  a := stay (0,0)
  b := reach hr ev
  x := 0
  y := 0
  startA := (flat_left hf).symm
  startB := (hook_start hr).trans (flat_right hf).symm
  endA := rfl
  endB := hook_end hr
  apart _ j _ _ l u := (hook_box (i := j) l u).2.2.symm
  inA _ _ _ := by omega
  inB i l _ := by
    rw [flat_free hf]
    change 0 < (hook r i).2 ∨ _
    simp only [reach,hook]
    split
    · exact Or.inr ⟨rfl,Or.inr ⟨eastRay (by omega),by omega⟩⟩
    exact Or.inl (by dsimp; omega)
  outA _ p _ _ h := by
    simp only [stay,offset,zero_add]
    exact fun e => excludes_left 6 (show free 6 (0,0) from e.symm ▸ h)
  outB i p l u h := by
    simp only [reach,offset,zero_add]
    change hook r i ≠ p
    rintro rfl
    have := hook_box l u
    simp only [free,↓reduceIte] at h
    omega
  room p h := by
    rw [flat_free hf]
    simp only [offset,zero_add]
    simp only [free,↓reduceIte] at h
    by_cases b : 0 < p.2
    · exact Or.inl b
    exact Or.inr ⟨by omega,Or.inl ⟨w,by omega⟩⟩

theorem turn_pays {M : ℤ → Prop} (hf : flat f) (w : west f) (eastRay : r ≠ 2 → east f)
    (hr : 2 ≤ r) (ev : r%2=0) (x : M 0) (y : M (R-r)) :
    (turn hf w eastRay hr ev).Pays R M (point (R-r)) := by
  simpa only [sub_zero,Finset.card_empty,zero_add] using
    (turn hf w eastRay hr ev).with_rung (Or.inr (by omega)) x y ∅ (by simp) (by simp)

end SquareFold.Drawing
