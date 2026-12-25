module

public import Mathlib.Data.Fin.Basic

/-! The 18 by 18 torus in SOURCE. The side-two triangular holes
have origins (0,0), (6,0) and (12,0). -/
@[expose] public section
namespace FccHP.Torus

abbrev Coord := Fin 18
abbrev Point := Coord × Coord
def pred (x : Coord) : Coord := ⟨(x.val+17)%18,by omega⟩
def succ (x : Coord) : Coord := ⟨(x.val+1)%18,by omega⟩
def west (p : Point) : Point := (pred p.1,p.2)
def south (p : Point) : Point := (p.1,pred p.2)
def east (p : Point) : Point := (succ p.1,p.2)
def north (p : Point) : Point := (p.1,succ p.2)

def up (p : Point) :=
  ¬(p.2.val = 0 ∧ p.1.val % 6 ≤ 1) ∧ ¬(p.2.val = 1 ∧ p.1.val % 6 = 0)

def down (p : Point) := ¬(p.2.val = 0 ∧ p.1.val % 6 = 0)

theorem pred_succ (x : Coord) : pred (succ x) = x := by
  apply Fin.ext
  simp only [pred,succ]
  omega

theorem succ_pred (x : Coord) : succ (pred x) = x := by
  apply Fin.ext
  simp only [pred,succ]
  omega

theorem adj_alive {p : Point} (m : up p) :
    down p ∧ down (west p) ∧ down (south p) := by
  simp only [up,down,west,south,pred] at *
  omega

def ConstantAlong (V : Point → Prop) := ∀ p, up p →
  (V p ↔ V (west p)) ∧ (V p ↔ V (south p))

variable {V : Point → Prop}

theorem row_two (h : ConstantAlong V) (x : Coord) : V (x,2) ↔ V (0,2) := by
  by_cases e : x.val = 0
  · rw [show x = 0 from Fin.ext e]
  have a : up (x,2) := by simp [up]
  exact (h _ a).1.trans (row_two h (pred x))
termination_by x.val
decreasing_by simp only [pred]; omega

theorem column (h : ConstantAlong V) (x y : Coord) (l : 2 ≤ y.val) :
    V (x,y) ↔ V (0,2) := by
  by_cases e : y.val = 2
  · rw [show y = 2 from Fin.ext e]
    exact row_two h x
  have a : up (x,y) := by simp only [up]; omega
  have m : 2 ≤ (pred y).val := by simp only [pred]; omega
  exact (h _ a).2.trans (column h x (pred y) m)
termination_by y.val
decreasing_by simp only [pred]; omega

theorem propagation (h : ConstantAlong V) {p : Point} (a : down p) :
    V p ↔ V (0,2) := by
  obtain ⟨x,y⟩ := p
  have one : V (x,1) ↔ V (0,2) := by
    have k := (h (x,2) (by simp [up])).2.symm.trans (row_two h x)
    rw [show south (x,2) = (x,1) by unfold south; simp only; congr 1] at k
    exact k
  by_cases e : 2 ≤ y.val
  · exact column h x y e
  by_cases z : y.val = 1
  · rw [show y = 1 from Fin.ext z]
    exact one
  have zero : y = 0 := Fin.ext (by change y.val = 0; omega)
  subst y
  have m : up (x,1) := by simp [down,up] at a ⊢; exact a
  have k := (h _ m).2.symm.trans one
  rw [show south (x,1) = (x,0) by unfold south; simp only; congr 1] at k
  exact k

end FccHP.Torus
