module

public import SquareFold.MixedReplay

/-! A finite comparison grid for two gap sizes. The zero split
tests one gap alone, so a second empty or overlapping slot need
not satisfy a nonnegative signed difference. -/
@[expose] public section
namespace SquareFold.Mixed
open Swing.Arcs.Proof

def Lock (X Y : ℕ → ℕ) (n a i h : ℕ) :=
  Le X Y n (idx n (i+1) false) (idx n i true) (64 + offset n a (i+1) - h)

def Cell (n a t L j h : ℕ) :=
  ∀ {X Y}, Wheel X Y n a → NoRoutes X Y n t →
    Lock X Y n a (if h = 0 then j else 0) (if h = 0 then L+1 else h) →
    Lock X Y n a j (L+1-h) → False

def Grid (n a t L : ℕ) := ∀ j, j < n → ∀ h, h ≤ L → Cell n a t L j (if j = 0 then 0 else h)

variable {X Y : ℕ → ℕ} {n a i t h L : ℕ}

theorem lock (w : Wheel X Y n a) (l : i < n) (pos : 0 < h)
    (g : h ≤ peak X Y i) : Lock X Y n a i h := by
  have z := Proof.read_at X Y n a w (i+1) (by omega) false
  unfold peak at g
  unfold Lock Le
  rw [read_zero X Y n i l]
  simp only [Bool.false_eq_true,ite_false,ite_true] at *
  omega

theorem Grid.ceiling (g : Grid n a t L) (pos : 0 < n) : Ceiling n a t L := by
  intro X Y w q
  have single (j : ℕ) (hj : j < n) : peak X Y j ≤ L := by
    by_contra! h
    have e := lock w hj (show 0 < L+1 by omega) h
    have b := g j hj 0 (by omega) w q
    rw [ite_self] at b
    exact b e e
  have u := single 0 pos
  refine ⟨u,fun j pos' hj => ?_⟩
  by_contra! high
  have := single j hj
  have h : 0 < peak X Y 0 := by omega
  have cell := g j hj (peak X Y 0) u w q
  rw [ite_eq_right pos'.ne'] at cell
  apply cell
  · rw [ite_eq_right h.ne',ite_eq_right h.ne']
    exact lock w pos h le_rfl
  exact lock w hj (by omega) (by omega)

theorem cases_zero {P : ℕ → Prop} : ∀ j, j < 0 → P j := by omega

theorem cases_add {P : ℕ → Prop} {k : ℕ} (head : P k) (tail : ∀ i, i < k → P i) :
    ∀ i, i < k+1 → P i := by
  intro i hi
  rcases (show i ≤ k by omega).lt_or_eq with l|rfl
  · exact tail i l
  exact head

theorem cells_row {n a t L j : ℕ}
    (h : ∀ i, i < L+1 → Cell n a t L j i) : ∀ i, i ≤ L → Cell n a t L j i :=
  fun i l => h i (by omega)

end SquareFold.Mixed
