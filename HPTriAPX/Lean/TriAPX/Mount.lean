module
public import TriAPX.Fan

/-! Place a strip at height 20T times its rank, with its first exit
directly above the leftmost slot. Travel to later slots is rightward. -/
@[expose] public section
namespace TriAPX.Slots
open Exit
variable {k r t u : ℕ} {T : ℤ}

theorem pitch (p : 0 < T) (a : t < u) :
    axis (10*T) t+10*T ≤ axis (10*T) u := by
  rw [axis,axis]
  have := mul_le_mul_of_nonneg_right (show ((t : ℤ)-3)+1 ≤ u-3 by omega) (show 0 ≤ 10*T by omega)
  nlinarith

structure Mount (k : ℕ) (T : ℤ) (r : ℕ) where
  j : ℤ
  valid : r < 4*k
  label : 0 < j
  room : 2*j+10 ≤ T

namespace Mount
variable (A : Mount k T r)

def small (k r : ℕ) := decide (r < 2*k)
def site (k : ℕ) (T : ℤ) (r t : ℕ) := axis (10*T) (slot k r t)
def level (k : ℕ) (T : ℤ) (r : ℕ) := 20*T*(height k r : ℤ)

include A

theorem scale : 10 ≤ T := by have := A.label; have := A.room; omega

theorem high : 20*T ≤ level k T r := by
  have p := A.scale
  have g : 1 ≤ (height k r : ℤ) := by have := A.valid; unfold height; omega
  unfold level
  exact le_mul_of_one_le_right (by omega) g

theorem spacing (a : t < u) (b : u < 4) :
    site k T r t+10*T ≤ site k T r u :=
  pitch (by have := A.scale; omega) (ordered A.valid a b)

def shift : Site :=
  (site k T r 0-outX (2*A.j+2) (small k r) 0,level k T r)

def origin (t : ℕ) := A.shift.1 + outX (2*A.j+2) (small k r) t

theorem aligned : A.origin 0 = site k T r 0 := by simp [origin,shift]

theorem increasing (a : t < u) (b : u < 4) : A.origin t < A.origin u :=
  add_lt_add_right (sorted (by have := A.label; omega) _ a b) _

theorem movement (b : t < 4) : A.origin t ≤ site k T r t := by
  rcases Nat.eq_zero_or_pos t with e|e
  · rw [e,A.aligned]
  have p := A.spacing e b
  have j := A.label
  have a := bounds (m := 2*A.j+2) (by omega) (small k r) t
  have g := bounds (m := 2*A.j+2) (by omega) (small k r) 0
  have := A.room
  simp only [origin,shift]
  omega

def fan (t : ℕ) (ht : t < 4) : Fan where
  x := A.origin t
  y := site k T r t
  h := level k T r-2
  b := level k T r-6+t
  right := A.movement ht
  up := by have := A.scale; have := A.high; omega
  down := by omega

theorem fan_clear (a : t < u) (b : u < 4) {z : Site}
    (x : (A.fan t (a.trans b)).route.visits z) (y : (A.fan u b).route.visits z) : False := by
  apply Fan.disjoint _ _ (A.increasing a b) _ _ x y
  · change site k T r t < site k T r u
    have := A.spacing a b
    have := A.scale
    omega
  simp only [fan]
  omega

end Mount
end TriAPX.Slots
