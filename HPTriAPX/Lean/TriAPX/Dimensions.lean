module
public import TriAPX.FloorRecovery

/-! Integer size choices in Section 8. Reserve a bound on all H
letters using the palette and the linear inventory bound. -/
@[expose] public section
namespace TriAPX.Patch
open Slots

structure Dimensions where
  n : ℕ
  N : ℕ
  D : DiskLabels
  live : 1 ≤ n
  columns : N ≤ 147*n
  palette : Code.palette ≤ D.wall

namespace Dimensions
variable (P : Dimensions)

def k := 200*P.n
def g := 100*P.n
def q := 47*P.n + (if (47*P.n)%2 = 0 then 1 else 0)
def B := ((upperRate P.D.bound * P.n : ℕ) : ℤ)
def E := tolerance P.k P.B
def K := 100*spanBudget P.k 35600

theorem counts : 1 ≤ P.g ∧ 8 ∣ P.k ∧ 47 ≤ P.q ∧ 47*P.n ≤ P.q ∧ P.q ≤ 47*P.n+1 ∧
    P.q%2 = 1 := by
  have := P.live
  unfold g k q
  split <;> omega

theorem reserve : 1 ≤ P.B := by
  have h : 1 ≤ upperRate P.D.bound := by unfold upperRate; omega
  have := Nat.mul_pos h P.live
  unfold B
  omega

theorem frame : 10 ≤ P.K ∧ P.K ≤ P.E ∧ 1000*P.B ≤ P.E := by
  let S : GuardScale P.k :=
    ⟨P.B,10^30*P.E,by have := P.live; unfold k; omega,P.reserve,le_rfl⟩
  have a : 10 ≤ P.K ∧ P.K ≤ S.charge ∧ 1000*(S.charge+P.B) ≤ P.E := S.ample
  have := P.reserve
  omega

theorem localMin : 10 ≤ P.D.error := by have := P.D.scales; omega

theorem hBound {α : Type} [Fintype α] {B : Triples α} (I : B.Inventory P.n P.D.bound) :
    ((hs B.word).card : ℤ) ≤ P.B := by
  have u := I.linear
  have := Finset.card_le_card (show starts B.word ⊆ hs B.word from Finset.filter_subset ..)
  unfold ceiling at u
  unfold Dimensions.B
  omega

end Dimensions
end TriAPX.Patch
