module

public import FccHP.PowerTrip

/-! Every contiguous portion of a port word follows the corresponding part of its walk. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I))

abbrev Walk (X I : Type) (n : ℕ) := X × Path I n

def point (w : Walk X I n) : ℕ → X
  | 0 => w.1
  | j+1 => if h : j < n then (P (point w j,w.2 ⟨j,h⟩)).1 else point w j

def port (w : Walk X I n) (j : Fin n) := (point P w j.val,w.2 j)

def piece (w : Walk X I n) (j k : ℕ) (h : j+k ≤ n) : Path I k :=
  fun i => w.2 ⟨j+i.val, by omega⟩

theorem advance (w : Walk X I n) (j : Fin n) :
    point P w (j.val+1) = (P (port P w j)).1 := by
  rw [point,dite_eq_left j.isLt]; rfl

theorem take_last (w : Walk X I n) (j k : ℕ) (h : j+(k+1) ≤ n) :
    piece w j (k+1) h = Fin.snoc (piece w j k (by omega)) (w.2 ⟨j+k,by omega⟩) := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; rfl
  | cast i => rw [Fin.snoc_castSucc]; rfl

theorem segment (w : Walk X I n) (j k : ℕ) (h : j+k ≤ n) :
    (trip P k (point P w j,piece w j k h)).1 = point P w (j+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [take_last,back,ih (by omega)]
    exact (advance P w ⟨j+k,by omega⟩).symm

theorem initial (w : Walk X I n) (i : Fin n) :
    (trip P i.val (w.1,piece w 0 i.val (by omega))).1 = (port P w i).1 := by
  change (trip P _ (point P w 0,_)).1 = point P w i.val
  rw [segment,Nat.zero_add]

end FccHP.Power
