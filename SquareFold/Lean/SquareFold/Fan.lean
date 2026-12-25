module

public import SquareFold.Capacity

/-! Section 3.1. A U-shaped path, a second turn, and a three-contact
construction at the first H. All lengths are unbounded. -/
@[expose] public section
namespace SquareFold.Fan
open SquareHP

/-- The origin is the first of three sites. The central H in the
eligibility graph has abscissa x, equal to zero or one. -/
def turn (u v x t : ℤ) : Site :=
  if t < 0 then (t,0)
  else if t ≤ u then (0,-t)
  else if t ≤ 2*u+1 then (1,t-(2*u+1))
  else if t ≤ 2*u+v+x then (t-2*u,0)
  else if t ≤ 2*u+1+2*v+x then (2*u+1+2*v+2*x-t,1)
  else (x,t-(2*u+2*v+x))

def triple (u v z t : ℤ) : Site :=
  if t ≤ u then (0,-t)
  else if t ≤ 2*u+1 then (1,t-(2*u+1))
  else if t ≤ 2*u+v then (t-2*u,0)
  else if t ≤ 2*u+1+2*v then (2*u+1+2*v-t,1)
  else if t ≤ 2*u+2*v+z then (0,t-(2*u+2*v))
  else if t ≤ 2*u+1+2*v+2*z then (-1,2*u+1+2*v+2*z-t)
  else (2*u+2*v+2*z-t,0)

theorem adj_iff (a b : Site) : Adj a b ↔
    (b.1-a.1 = 1 ∧ b.2-a.2 = 0) ∨ (b.1-a.1 = -1 ∧ b.2-a.2 = 0) ∨
    (b.1-a.1 = 0 ∧ b.2-a.2 = 1) ∨ (b.1-a.1 = 0 ∧ b.2-a.2 = -1) := by
  simp only [Adj,dirs,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub]

variable {u v x z : ℤ}

set_option maxHeartbeats 1000000 in
theorem turn_inj (c : 0 ≤ x) (d : x ≤ 1) :
    Function.Injective (turn u v x) := by
  intro i j e
  unfold turn at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

set_option maxHeartbeats 1000000 in
theorem turn_step (a : 1 ≤ u) (b : 1 ≤ v) (c : 0 ≤ x) (d : x ≤ 1) (i : ℤ) :
    Adj (turn u v x i) (turn u v x (i+1)) := by
  unfold turn
  split_ifs <;> simp only [adj_iff] <;> omega

set_option maxHeartbeats 1000000 in
theorem triple_inj {i j : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (e : triple u v z i = triple u v z j) : i=j := by
  unfold triple at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

set_option maxHeartbeats 1000000 in
theorem triple_step (a : 1 ≤ u) (b : 1 ≤ v) (c : 1 ≤ z) (i : ℤ) :
    Adj (triple u v z i) (triple u v z (i+1)) := by
  unfold triple
  split_ifs <;> simp only [adj_iff] <;> omega

theorem turn_points (a : 1 ≤ u) (b : 1 ≤ v) (c : 0 ≤ x) (d : x ≤ 1) :
    turn u v x 0 = (0,0) ∧ turn u v x (2*u+1) = (1,0) ∧
    turn u v x (2*u+1+2*v+x) = (x,1) := by
  unfold turn
  refine ⟨?_,?_,?_⟩ <;> split_ifs <;> apply Prod.ext <;> dsimp only <;> omega

theorem triple_points (a : 1 ≤ u) (b : 1 ≤ v) (c : 1 ≤ z) :
    triple u v z 0 = (0,0) ∧ triple u v z (2*u+1) = (1,0) ∧
    triple u v z (2*u+1+2*v) = (0,1) ∧ triple u v z (2*u+1+2*v+2*z) = (-1,0) := by
  unfold triple
  refine ⟨?_,?_,?_,?_⟩ <;> split_ifs <;> apply Prod.ext <;> dsimp only <;> omega

/-- Read in either direction. The free parameter o is an original index. -/
def draw (w : Word) (rev : Bool) (o : ℤ)
    (a : 1 ≤ u) (b : 1 ≤ v) (c : 0 ≤ x) (d : x ≤ 1) : Fold w where
  pos i := turn u v x (if rev then o-i.val else i.val-o)
  unique := by
    intro i j eq
    have h := turn_inj c d eq
    apply Fin.ext
    split at h <;> omega
  step := by
    intro i j e
    split
    · apply adj_symm
      rw [show o-(i.val : ℤ) = o-(j.val : ℤ)+1 by omega]
      exact turn_step a b c d _
    · rw [show (j.val : ℤ)-o = (i.val : ℤ)-o+1 by omega]
      exact turn_step a b c d _

def atStart (w : Word) (a : 1 ≤ u) (b : 1 ≤ v) (c : 1 ≤ z) : Fold w where
  pos i := triple u v z i.val
  unique := by
    intro i j e
    have h := triple_inj (Int.natCast_nonneg _) (Int.natCast_nonneg _) e
    apply Fin.ext
    omega
  step := by
    intro i j e
    rw [show (j.val : ℤ) = (i.val : ℤ)+1 by omega]
    exact triple_step a b c _

end SquareFold.Fan
