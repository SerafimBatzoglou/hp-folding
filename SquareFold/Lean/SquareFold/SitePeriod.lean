module

public import SquareFold.DrawingCut

/-! Absolute integer representatives of positions on a padded
circle. Left coordinates increase forward. A right coordinate y
places its site at −1−y. The reading can point either way. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Rung Drawing
open SquareFold.Units

variable {w : Word}

structure Board (w : Word) where
  sites : Finset (Idx w)
  n : ℤ
  base : ℤ
  fits : (w.length:ℤ) ≤ n
  pos : 0 < n
  even : n%2=0

def gap (x y : ℤ) := -1-x-y

namespace Board
variable (b : Board w) {x i : ℤ}

def hit (x : ℤ) := ∃ j ∈ b.sites, (j.val:ℤ) = (x+b.base)%b.n
def right (y : ℤ) := b.hit (-1-y)
def origin (x : ℤ) := (x+b.base)%b.n
def after (x i : ℤ) := b.hit (x+i)

theorem bounds (x : ℤ) : 0 ≤ b.origin x ∧ b.origin x < b.n :=
  ⟨Int.emod_nonneg _ b.pos.ne',Int.emod_lt_of_pos _ b.pos⟩

theorem plus (x : ℤ) : b.hit (x+b.n) ↔ b.hit x := by
  unfold hit
  rw [show x+b.n+b.base=x+b.base+b.n by omega,Int.add_emod_right]

theorem minus (x : ℤ) : b.hit (x-b.n) ↔ b.hit x := by
  unfold hit
  rw [show x-b.n+b.base=x+b.base-b.n by omega,Int.sub_emod_right]

theorem present (l : 0 ≤ i) (u : i < b.n) (h : b.hit (x+i)) :
    Present b.sites b.n (b.origin x) i := by
  obtain ⟨j,m,e⟩ := h
  have q := b.bounds x
  have a : (j.val:ℤ) = (b.origin x+i)%b.n := by
    rw [origin,Int.emod_add_emod,e,show x+i+b.base=x+b.base+i by omega]
  refine ⟨j,m,?_⟩
  unfold tick
  by_cases lt : b.origin x+i < b.n
  · rw [Int.emod_eq_of_lt (by omega) lt] at a
    split <;> omega
  rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)] at a
  split <;> omega

theorem opposite (x y i : ℤ) : b.after x (gap x y-i) = b.right (y+i) := by
  rw [after,right,show x+(gap x y-i) = -1-(y+i) by unfold gap; omega]

end Board

def period (w : Word) : ℤ := w.length + 4 + (w.length:ℤ)%2

def board (rev : Bool) (t : Finset (Idx w)) : Board w where
  sites := readSites rev t
  n := period w
  base := if rev then (w.length:ℤ)-1 else 0
  fits := by unfold period; omega
  pos := by unfold period; omega
  even := by unfold period; omega

theorem physical (rev : Bool) {t : Finset (Idx w)} {i : Idx w} (m : i ∈ t) :
    (board rev t).hit (coord rev i) := by
  have bound := i.isLt
  cases rev with
  | false =>
    refine ⟨i,m,?_⟩
    change (i.val:ℤ) = ((i.val:ℤ)+0)%period w
    rw [add_zero,Int.emod_eq_of_lt (by omega) (by unfold period; omega)]
  | true =>
    refine ⟨i.rev,Finset.mem_image_of_mem Fin.rev m,?_⟩
    change (i.rev.val:ℤ) = (-(i.val:ℤ)+((w.length:ℤ)-1))%period w
    rw [Int.emod_eq_of_lt (by omega) (by unfold period; omega),Fin.val_rev]
    omega

end SquareFold.Sites
