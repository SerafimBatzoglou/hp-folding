module
public import TriAPX.Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-! Counterclockwise directions. Number a triangle incident to a
vertex by the ray immediately clockwise from its interior. -/
@[expose] public section
namespace TriAPX
open Finset

abbrev Ray := Fin 6

def vec : Ray → Site
  | 0 => (1,0)
  | 1 => (1,1)
  | 2 => (0,1)
  | 3 => (-1,0)
  | 4 => (-1,-1)
  | 5 => (0,-1)

def move (z : Site) (i : Ray) := z + vec i
def opp (i : Ray) : Ray := i + 3
def before (i : Ray) : Ray := i + 5

theorem vec_inj : Function.Injective vec := by
  have t : ∀ i j : Ray, vec i = vec j → i = j := by decide +kernel
  exact fun _ _ => t _ _

theorem move_inj (z : Site) : Function.Injective (move z) :=
  fun _ _ h => vec_inj (add_left_cancel h)

theorem move_back (z : Site) (i : Ray) : move (move z i) (opp i) = z := by
  have t : ∀ j : Ray, vec j + vec (opp j) = 0 := by decide +kernel
  rw [move,move,add_assoc,t,add_zero]

theorem Adj.ray {z u : Site} (h : Adj z u) : ∃ i, move z i = u := by
  have t : ∀ d ∈ dirs, ∃ i, vec i = d := by decide +kernel
  obtain ⟨i,hi⟩ := t _ h
  exact ⟨i,by rw [move,hi,add_sub_cancel]⟩

/-- Any bounded circulation on the triangular grid. Only a right
cutoff is needed to define the potential. -/
structure Flow where
  val : Site → Site → ℤ
  skew : ∀ z u, val z u = -val u z
  balance : ∀ z, ∑ i : Ray, val z (move z i) = 0
  east : ℤ
  stop : ∀ z, east < z.1 → ∀ u, val z u = 0

namespace Flow
variable (F : Flow)

def E (x y : ℤ) := F.val (x,y) (x+1,y)
def D (x y : ℤ) := F.val (x,y) (x+1,y+1)
def N (x y : ℤ) := F.val (x,y) (x,y+1)

theorem conservation (x y : ℤ) :
    F.E x y + F.D x y + F.N x y =
    F.E (x-1) y + F.D (x-1) (y-1) + F.N x (y-1) := by
  have h := F.balance (x,y)
  have t (f : Ray → ℤ) :
      ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [t] at h
  simp only [move,vec,Prod.mk_add_mk,add_zero,← sub_eq_add_neg] at h
  unfold E D N
  rw [F.skew (x-1,y),F.skew (x-1,y-1),F.skew (x,y-1)]
  simp only [sub_add_cancel]
  omega

end Flow
end TriAPX
