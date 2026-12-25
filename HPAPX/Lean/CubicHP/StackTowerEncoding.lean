module

public import CubicHP.StackTowerMultiply

/-! Laws relating the bit programs to the coordinates of an arbitrary tower layer. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open Tower QuadraticAlgebra
open scoped Tower.Chart
variable {F : Type} [Field F] {n d : ℕ} {T : Chart F n} {enc : F → Tape}

def zeros (d : ℕ) := List.replicate (2^d) false
def unitBits (d : ℕ) := true :: List.replicate (2^d-1) false

structure Encodes (d : ℕ) (c : F) (u : F → Tape) : Prop where
  size : ∀ a, (u a).length = 2^d
  zero : u 0 = zeros d
  one : u 1 = unitBits d
  add : ∀ a b, u (a+b) = plus (u a) (u b)
  generator : ∀ a, u (c*a) = shift d (u a)
  inverse : ∀ a, u (c⁻¹*a) = unshift d (u a)
  mul : ∀ a b, u (a*b) = times d (u a) (u b)

def basic (v : ZMod 2) : Tape := [finTwoEquiv ((ZMod.finEquiv 2).symm v)]

theorem baseLaw : Encodes 0 (1 : ZMod 2) basic := by
  refine ⟨fun _ => rfl,rfl,rfl,?_,?_,?_,?_⟩ <;> decide +kernel

theorem split_zero (d : ℕ) : zeros (d+1) = zeros d ++ zeros d := by
  simp only [zeros,pow_succ,mul_two,List.replicate_add]

theorem split_unit (d : ℕ) : unitBits (d+1) = unitBits d ++ zeros d := by
  have pos := Nat.two_pow_pos d
  rw [unitBits,unitBits,zeros,show 2^(d+1)-1 = (2^d-1)+2^d by rw [pow_succ]; omega,
    List.replicate_add,List.cons_append]

theorem parts (d : ℕ) (a b : Tape) (h : a.length = 2^d) :
    lo d (a++b) = a ∧ hi d (a++b) = b :=
  ⟨List.take_left' h,List.drop_left' h⟩

theorem pairSize (p : 0 < n) (e : Encodes d T.x (pack T enc)) (a : Next T.x) :
    (pack (T.double p) enc a).length = 2^(d+1) := by
  rw [halves,List.length_append,e.size,e.size,pow_succ,mul_two]

theorem pairAdd (p : 0 < n) (e : Encodes d T.x (pack T enc)) (a b : Next T.x) :
    pack (T.double p) enc (a+b) = plus (pack (T.double p) enc a) (pack (T.double p) enc b) := by
  rw [halves,halves,halves,re_add,im_add,e.add,e.add]
  exact (List.zipWith_append ((e.size a.re).trans (e.size b.re).symm)).symm

end CubicHP.Machine.Stack.BinaryTower
