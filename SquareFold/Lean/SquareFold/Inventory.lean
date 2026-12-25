module

public import SquareFold.FlagTable

/-! Test the power of the preliminary numerical conditions. A passing
inventory is a tuple of numbers only. It need not come from a word. -/
@[expose] public section
namespace SquareFold.Middle

structure Inventory where
  N : ℤ
  L : ℤ
  a : ℤ
  b : ℤ
  u : ℤ
  p : ℤ
  i : ℤ
  z : ℤ
  G : ℤ

def firstTests (id : Fin 292) (w : Inventory) : Bool :=
  let m : ℤ := ((entry id).1-1)/2
  let r : ℤ := (entry id).1/2
  let t : ℤ := (entry id).2-1
  let T := 2*t+1
  let N := w.N
  let L := w.L
  let a := w.a
  let b := w.b
  let u := w.u
  let p := w.p
  let x := N-a
  let y := L-b
  let k := 2*b-L
  let J := N*L+2*a*b-T*(a+b)
  let K := 2*u-J
  let D := v L T b a
  let Q := 2*a*L-2*b^2+k^2-2*a*t
  let delta := max 0 (a+b-(N-2*x)*k)
  let H := fun z : ℤ => max 0 (z-x)*max 0 (z-3)
  let G := w.G
  let gain := fun q : ℤ => 7*q^2-32*q
  let i := w.i
  let z := w.z
  decide (((N=m ∧ L=r) ∨ (N=r ∧ L=m)) ∧
    N ≤ 2*a ∧ a ≤ N ∧ L ≤ 2*b ∧ b ≤ L ∧ b < a ∧
    0 ≤ u ∧ u ≤ min (N+2*y) (L+2*x) ∧ u ≤ 2*m ∧
    96*(J+2*m) ≤ 448*u-7*u^2 ∧ D ≤ 4*min u L ∧
    7*u^2 ≤ 64*(K+u) ∧ J ≤ 10 ∧ 2*u-10 ≤ G ∧ G ≤ K ∧
    2*G+delta+6*max 0 (m-u) ≤ 3*K ∧
    gain (u/2) ≤ 16*G ∧ gain ((u+1)/2) ≤ 16*G ∧
    0 ≤ p ∧ u-2*x ≤ p ∧ D ≤ 4*p ∧ Q ≤ 2*p ∧ p ≤ min u L ∧
    H (p/2)+H ((p+1)/2) ≤ K ∧
    0 ≤ z ∧ z ≤ i ∧ i ≤ min u (min (a-b) b) ∧ i+z ≤ u ∧ i*(i-3) ≤ K ∧
    2*(D-4*u-2*x)+expense x y k i z ≤ 0)

end SquareFold.Middle
