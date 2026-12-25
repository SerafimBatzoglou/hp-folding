module

public import CubicHP.PowerGraph
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! An executable seed over the prime field of size 257. Its eight
    coordinates are also the four pairs that label the next level. -/
@[expose] public section
namespace CubicHP.Mix

abbrev K := ZMod 257
abbrev Label := Space K 8
def degree := 257^8

instance prime257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

def digits : Label ≃ Fin degree :=
  (Equiv.arrowCongr (Equiv.refl (Fin 8)) (ZMod.finEquiv 257).symm.toEquiv).trans
    finFunctionFinEquiv

def pack : Label ≃ ((K × K) × (K × K)) × ((K × K) × (K × K)) where
  toFun x := (((x 0,x 1),(x 2,x 3)),((x 4,x 5),(x 6,x 7)))
  invFun p := ![p.1.1.1,p.1.1.2,p.1.2.1,p.1.2.2,p.2.1.1,p.2.1.2,p.2.2.1,p.2.2.2]
  left_inv x := by
    funext i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      revert i
      decide
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  right_inv _ := rfl

def graphs (j : ℕ) : Moves (Fin (degree^j)) (Fin degree) :=
  tower (seed K 8) digits pack j ∘ digits.symm

theorem graphs_bound (j : ℕ) : Shrinks (graphs j) (1/16) := by
  have enough : 224 ≤ Fintype.card K := by rw [ZMod.card]; decide
  exact relabel_bound _ digits.symm (tower_bound _ digits pack (small enough) j)

end CubicHP.Mix
