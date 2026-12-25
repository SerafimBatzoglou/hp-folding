module

public import FccHP.Cells
public import Mathlib.Algebra.Ring.Int.Defs

/-! Linear projections read the two row indices from a physical site.
The bounds use only the size of the box and are independent of path length. -/
@[expose] public section
namespace FccHP
variable {x y d v p q : Site} {r : ℕ}

def dot (a b : Site) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

theorem dot_comm (a b : Site) : dot a b = dot b a := by
  simp only [dot,mul_comm]

theorem dot_add (a b c : Site) : dot (a+b) c = dot a c + dot b c := by
  simp only [dot,Prod.fst_add,Prod.snd_add,Int.add_mul]
  abel

theorem dot_neg (a b : Site) : dot (-a) b = -dot a b := by
  simp only [dot,Prod.fst_neg,Prod.snd_neg,Int.neg_mul]
  abel

theorem dot_sub (a b c : Site) : dot (a-b) c = dot a c - dot b c := by
  rw [sub_eq_add_neg,dot_add,dot_neg,sub_eq_add_neg]

theorem dot_scale (n : ℕ) (a b : Site) : dot (n • a) b = n * dot a b := by
  induction n with
  | zero => simp [dot]
  | succ n h => rw [succ_nsmul,dot_add,h,Nat.cast_succ,Int.add_mul,one_mul]

theorem dot_self (h : d ∈ dirs) : dot d d = 2 :=
  (show ∀ u ∈ dirs, dot u u = 2 by decide +kernel) _ h

theorem dot_adj (u : d ∈ dirs) (s : p ∈ dirs) (a : Adj d p) : dot d p = 1 :=
  (show ∀ i ∈ dirs, ∀ j ∈ dirs, Adj i j → dot i j = 1 by decide +kernel) _ u _ s a

theorem dot_box (h : y ∈ box r x) (u : d ∈ dirs) :
    -2*(r : ℤ) ≤ dot y d - dot x d ∧ dot y d - dot x d ≤ 2*(r : ℤ) := by
  simp only [box,band,Finset.mem_product,Finset.mem_Icc] at h
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [dot] <;> omega

theorem Frame.dv (b : Frame d v p q) : dot d v = 0 := by
  have h := congrArg (fun t => dot t v) b.sum
  have a := dot_adj b.axis b.up b.up'
  have c := dot_adj b.axis b.down b.down'
  rw [dot_comm] at a c
  rw [dot_add,dot_add,dot_self b.axis] at h
  omega

theorem Frame.pq (b : Frame d v p q) : dot p q = 0 := by
  have h := congrArg (fun t => dot t q) b.sum
  rw [dot_add,dot_add,dot_self b.down,dot_adj b.normal b.down b.exchange.shifted,
    dot_adj b.axis b.down b.down'] at h
  omega

namespace Fold
variable {w : Word} {f : Fold w} {h : ℕ → Site} {n i j : ℕ}

/-- Projection on the axial and transverse directions. Neither changes
when a cell's central translation is taken. -/
theorem Half.project (a : f.Half x (x+n • (-v)) d v p n n h) (b : Frame d v p q)
    (hi : i ≤ n) (s : hit d v h i j y) :
    dot y v - dot x v = (i : ℤ) + 2*j - 2*n ∧
    (dot y p - dot x p) - (dot y q - dot x q) = 2*(i : ℤ) := by
  have p1 : dot p v = 1 := (dot_comm _ _).trans (dot_adj b.axis b.up b.up')
  have q1 : dot v q = 1 := dot_adj b.axis b.down b.down'
  have dp := dot_adj b.normal b.up b.shifted
  have dq := dot_adj b.normal b.down b.exchange.shifted
  have eq : dot (h i) v = dot x v + i - 2*n ∧
      (dot (h i) p - dot x p) - (dot (h i) q - dot x q) = 2*(i : ℤ) := by
    clear s
    induction i with
    | zero =>
      rw [a.zero,dot_add,dot_add,dot_add,dot_scale,dot_scale,dot_scale,dot_neg,dot_neg,dot_neg,
        dot_self b.axis,dot_comm v p,p1,q1]
      omega
    | succ i ih =>
      have ih' := ih (by omega)
      rcases a.step i hi with l|l <;>
        simp only [l,dot_sub,dot_add,b.dv,p1,dp,dq,dot_self b.up,b.pq] <;> omega
  rcases s with e|e <;>
    simp only [e,dot_add,dot_scale,dot_self b.axis,dot_comm v p,p1,q1,dp,dq,b.dv] <;> omega

theorem Half.interior (a : f.Half x (x+n • (-v)) d v p n n h) (b : Frame d v p q)
    (hi : i ≤ n) (s : hit d v h i j y) (inside : y ∈ box r x) (margin : 4*r < n) :
    i < n ∧ 0 < j ∧ i+j < 2*n := by
  have h1 := dot_box inside b.axis
  have h2 := dot_box inside b.up
  have h3 := dot_box inside b.down
  have h4 := a.project b hi s
  omega

end Fold
end FccHP
