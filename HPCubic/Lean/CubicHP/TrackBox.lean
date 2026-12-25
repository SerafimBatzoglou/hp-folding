module

public import CubicHP.TrackImmediate

/-! The stretched entrance and the fixed eight-step cap of tag 123. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def ramp (u i : ℕ) : Site :=
  if i ≤ u/2 then (0,0,-(i:ℤ)) else (0,1,(i:ℤ)-u-1)

def boxPoints : List Site :=
  [(0,1,-1),(0,1,0),(0,2,0),(0,2,-1),(1,2,-1),(1,1,-1),(1,1,0),(1,2,0),(2,2,0)]

def boxEnd (i : ℕ) := boxPoints[i]?.getD (0,0,0)

def boxPath (u i : ℕ) := if i < u then ramp u i else boxEnd (i-u)

variable {u i j : ℕ}

theorem ramp_run (e : u%2 = 0) : Weave.Run (ramp u) u := by
  constructor
  · intro i l j m
    unfold ramp
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro i l
  unfold ramp
  split_ifs <;> simp [Adj,dirs,Prod.mk_sub_mk] <;> omega

theorem box_left (p : 2 ≤ u) (l : i ≤ u) : boxPath u i = ramp u i := by
  rcases l.eq_or_lt with rfl|a
  · rw [boxPath,ite_eq_right (by omega),Nat.sub_self,ramp,ite_eq_right (by omega)]
    change ((0,1,-1) : Site) = _
    simp
  exact ite_eq_left a

theorem box_right (l : u ≤ i) : boxPath u i = boxEnd (i-u) := ite_eq_right l.not_gt

theorem box_point (u i : ℕ) : boxPath u (u+i) = boxEnd i := by
  rw [box_right (by omega),Nat.add_sub_cancel_left]

theorem box_apart (a : i < u) (b : u ≤ j) (c : j ≤ u+8) :
    boxPath u i ≠ boxPath u j := by
  have check : ∀ n : Fin 9, let v := boxEnd n
                1 ≤ Y v ∧ (X v = 0 → Y v = 1 → -1 ≤ Z v) := by decide
  obtain ⟨x,y⟩ := check ⟨j-u,by omega⟩
  change 1 ≤ Y (boxEnd (j-u)) at x
  change X (boxEnd (j-u)) = 0 → Y (boxEnd (j-u)) = 1 → -1 ≤ Z (boxEnd (j-u)) at y
  rw [box_right b,boxPath,ite_eq_left a]
  intro h
  rw [← h] at x y
  unfold ramp at x y
  split at x <;> rename_i v
  · contradiction
  rw [ite_eq_right v] at y
  have := y rfl rfl
  simp only [Z] at this
  omega

theorem box_run (p : 2 ≤ u) (e : u%2 = 0) : Weave.Run (boxPath u) (u+8) := by
  have r := ramp_run e
  constructor
  · intro i l j m h
    by_cases x : i < u
    · by_cases y : j < u
      · rw [box_left p x.le,box_left p y.le] at h
        exact r.simple i x.le j y.le h
      exact False.elim (box_apart x (by omega) m h)
    by_cases y : j < u
    · exact False.elim (box_apart y (by omega) l h.symm)
    have check : ∀ a b : Fin 9, boxEnd a = boxEnd b → a.val = b.val := by decide
    rw [box_right (by omega : u ≤ i),box_right (by omega : u ≤ j)] at h
    have : i-u = j-u := check ⟨_,by omega⟩ ⟨_,by omega⟩ h
    omega
  intro i l
  by_cases x : i < u
  · rw [box_left p x.le,box_left p (by omega)]
    exact r.step i x
  have check : ∀ a : Fin 8, Adj (boxEnd a) (boxEnd (a+1)) := by decide
  rw [box_right (by omega : u ≤ i),box_right (by omega : u ≤ i+1),
    show i+1-u = i-u+1 by omega]
  exact check ⟨i-u,by omega⟩

theorem box_zone (free : Bool) (l : i < u+8) : Slab 2 free (boxPath u i) := by
  by_cases a : i < u
  · rw [boxPath,ite_eq_left a,ramp]
    split <;> constructor <;> simp [X,Y,Z]
    omega
  have check : ∀ n : Fin 8, let v := boxEnd n
      X v ≤ Y v ∧ Z v ≤ 0 ∧ 0 ≤ X v+Y v ∧ X v+Y v < 4 := by decide
  obtain ⟨b,c,d,f⟩ := check ⟨i-u,by omega⟩
  rw [box_right (by omega)]
  exact ⟨b,c,d,.inl f⟩

end CubicHP.Ratio.Slide.Board
