module
public import TriAPX.PaddedLine

/-! A nonempty consecutive list of anchors on one side of the slit.
Their coordinates increase in the direction of reading. -/
@[expose] public section
namespace TriAPX.Patch
open Finset

def orderX (f : Bool) (x : ℤ) := if f then x else -x

theorem orderInv (f : Bool) (x : ℤ) : orderX f (orderX f x) = x := by
  cases f <;> simp [orderX]

namespace Dimensions
structure Group (P : Dimensions) where
  f : Bool
  first : ℕ
  n : ℕ
  pos : 0 < n
  fit : first+n ≤ P.count f

namespace Group
variable {P : Dimensions} (G : P.Group)

def x (i : ℕ) := P.relative G.f (G.first+i)
def w (i : ℕ) := P.stripWidth G.f (G.first+i)
def loc (i : ℕ) := orderX G.f (G.x i)
def extra (i : ℕ) := P.anchors.delay G.f (G.first+i) - P.anchors.delay G.f G.first
def span := G.loc (G.n-1)-G.loc 0+G.w (G.n-1)
def duration := G.span+G.extra G.n
def arrival (i : ℕ) := G.loc i-G.loc 0+G.extra i

theorem spaced {i : ℕ} (h : i+1 < G.n) : G.loc i+G.w i < G.loc (i+1) := by
  have g := P.spaced G.f (i := G.first+i) (j := G.first+(i+1)) (by omega)
    ((Nat.add_lt_add_left h G.first).trans_le G.fit)
  have := P.widthBound G.f (G.first+i)
  have := P.room
  unfold loc x w orderX
  split_ifs at g ⊢ <;> omega

def gap : ℕ → ℤ
  | 0 => 10
  | i+1 => if i+1 < G.n then G.loc (i+1)-G.loc i-G.w i else 10

def line : Strip.Line where
  label i := markLabel P.count G.f (G.first+i)
  positive i := lt_of_le_of_lt (Nat.zero_le _) (Code.label_range (alphabet G.f) (P.count G.f) (G.first+i)).1
  gap := G.gap
  space i := by
    cases i with
    | zero => exact (by decide : (0 : ℤ) < 10)
    | succ i =>
      rw [gap]
      split
      · rename_i h
        have := G.spaced h
        omega
      decide

theorem width (i : ℕ) : G.line.width i = G.w i := rfl

theorem socket {i : ℕ} (h : i < G.n) :
    G.line.socket i = 10+G.loc i-G.loc 0 := by
  induction i with
  | zero =>
    have e : G.line.socket 0 = 0+10 := rfl
    rw [e]; ring
  | succ i ih =>
    have g : G.line.gap (i+1) = G.loc (i+1)-G.loc i-G.w i := ite_eq_left h
    rw [Strip.Line.socket,(G.line.geometry i).1,g,G.width,ih (by omega)]
    ring

theorem last : G.line.x G.n = 10+G.span ∧ G.line.gap G.n = 10 := by
  have t : G.n-1+1 = G.n := Nat.sub_add_cancel G.pos
  have u := (G.line.geometry (G.n-1)).1
  rw [t,G.socket (by omega),G.width] at u
  refine ⟨by rw [u,span]; ring,?_⟩
  have e : G.line.gap (G.n-1+1) = 10 := by
    change G.gap (G.n-1+1) = 10
    rw [gap,ite_eq_right (by omega)]
  rwa [t] at e

theorem sum (i : ℕ) : ∑ j ∈ range i, G.line.width j = G.extra i := by
  induction i with
  | zero => simp [extra]
  | succ i ih =>
    have g : G.line.width i = P.anchors.width G.f (G.first+i) := rfl
    rw [sum_range_succ,ih,g,extra,extra,← Nat.add_assoc,P.anchors.increase]
    ring

theorem reading {i : ℕ} (h : i < G.n) : G.line.tick i = 10+G.arrival i := by
  rw [G.line.tickSum,G.socket h,G.sum,arrival]
  ring

theorem length : G.line.tick G.n = G.duration+20 := by
  rw [G.line.tickSum,Strip.Line.socket,G.last.1,G.last.2,G.sum,duration]
  ring

end Group
end Dimensions
end TriAPX.Patch
