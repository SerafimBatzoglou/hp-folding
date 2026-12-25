module

public import FccHP.StraightExits
public import FccHP.OneChain
public import FccHP.TrioKeys

/-! Bounds in routing coordinates. Row and lane margins are
deliberately much larger than the needed square of tiles. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {G : Grid} {I J : Finset Grid.Key}
  {B u v y : ℤ} {x : Site} {w w' : Word} {S : Strand w} {T : Strand w'}

def Index (B : ℤ) (n : ℕ) (k : Grid.Key) :=
  0 ≤ k.1 ∧ k.1 < 2*(n:ℤ) ∧ 0 ≤ k.2.1 ∧ k.2.1 ≤ B ∧ 0 ≤ k.2.2 ∧ k.2.2 ≤ 7*B

theorem marker_upper (pos : 0 < bits) (i : ℕ) :
    marker pos i ≤ (i * cap bits : ℕ) := by
  induction i with
  | zero => simp [marker]
  | succ i ih =>
    rw [marker,Nat.succ_mul]
    have up := (seven bits pos).upper (tick bits pos i).label
    unfold half
    omega

theorem origin_eq (bits p : ℕ) : 2 * origin bits p = period bits * p := by
  unfold origin period
  rw [Nat.mul_assoc 108,Nat.mul_assoc 216]
  omega

theorem bounds_size (pos : 0 < bits) (hp : 0 < p) (g : ℕ) :
    0 < origin bits p ∧ 2*(origin bits p : ℤ) ≤ size bits p g ∧
    (cap bits : ℤ) ≤ size bits p g ∧ (g:ℤ)+100 ≤ size bits p g := by
  have ord : 0 < origin bits p := Nat.mul_pos (Nat.mul_pos (by decide) pos) hp
  have top : 0 < period bits*p := by rw [← origin_eq]; omega
  have cp : 0 < cap bits := by unfold cap base; omega
  have := Nat.le_mul_of_pos_left (cap bits) top
  have := Nat.le_mul_of_pos_right (period bits*p) cp
  have := origin_eq bits p
  unfold size
  omega

theorem box_h (pos : 0 < bits) (hp : 0 < p) (g : ℕ) :
    -(size bits p g) ≤ (board pos).atX (-1) ∧
    (board pos).atX (2*(origin bits p : ℤ)) ≤ size bits p g := by
  have cp := (bounds_size pos hp g).2.2.1
  constructor
  · change _ ≤ axisX pos (-1)
    rw [axisX,ite_eq_left (by decide),neg_one_mul]
    have := (seven bits pos).upper (tick bits pos 0).flip.label
    unfold half
    omega
  · change axisX pos (2*(origin bits p : ℤ)) ≤ _
    have up := marker_upper pos (period bits*p)
    rw [show 2*(origin bits p:ℤ) = (period bits*p:ℕ) by exact_mod_cast origin_eq bits p,axisX_nat]
    unfold size
    omega

theorem board_room (hp : 0 < p) {k : Grid.Key}
    (m : Index (size bits p g) (origin bits p) k)
    (h : cart x ∈ ((board pos).part k).sites) :
    Room (size bits p g) x ∧ x.2.1 < 12*size bits p g := by
  rcases x with ⟨X,Y,Z⟩
  obtain ⟨l,r,z,y⟩ := (board pos).coords (x := X) (y := Y) (z := Z) h
  have lim := bounds_size pos hp g
  have ext := box_h pos hp g
  unfold Index at m
  have a := (board pos).increasing.monotone (show -1 ≤ k.1-1 by omega)
  have b := (board pos).increasing.monotone (show k.1+1 ≤ 2*(origin bits p:ℤ) by omega)
  dsimp [Room]
  unfold height at y
  omega

end FccHP.Stack
