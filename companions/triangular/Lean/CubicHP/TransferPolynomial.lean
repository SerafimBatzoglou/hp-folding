module

public import CubicHP.TransferWidth

/-! A single polynomial in the largest gate count for every fixed number of thresholds. -/
@[expose] public section
namespace CubicHP.TransferSize

open Polynomial Amplify BinarySource Normalize

/-- Coefficients may depend on the fixed ratio and the fixed amplifier. -/
noncomputable def poly (c r J : ℕ) : Polynomial ℕ :=
  let m := C multiplier * ((C 2 * (X+C 1))^c * (X+C 1))
  let t := C 4 * (C (2^(2*r)) + C J*m) * C ((r^100)^J)
  let q := C (K (r^4)) * (C (2^(2*r)) + C 6*t)
  C 1 + C 6*t*(C 78*(q+C 1) + C 10000*(t+q+C 10) + C 1)

theorem evaluated (c r J g : ℕ) : (poly c r J).eval g = budget c r J g := by
  simp only [poly,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  rfl

noncomputable def outputBound (J : ℕ) :=
  poly fixed.scale (Threshold.parameter (Q threshold) 36 J) J

theorem polynomial_length (J n g : ℕ) (program : Fin J → Circuit (bits n))
    (bound : ∀ i, (program i).gates ≤ g) :
    (Direction.target program).length ≤ (outputBound J).eval g := by
  rw [outputBound,evaluated,Direction.target,Direction.bits,List.length_map]
  exact width amplifier program g bound

theorem polynomial_witness (J n g : ℕ) (program : Fin J → Circuit (bits n))
    (bound : ∀ i, (program i).gates ≤ g) :
    Bounded (Direction.hp (Direction.target program)) (3*(outputBound J).eval g) := by
  have h := polynomial_length J n g program bound
  simp only [Direction.target,Direction.bits,List.length_map] at h
  rw [Direction.hp,Direction.target,Direction.word_bits]
  exact fun y e => (Direction.bounded _ y e).trans
    (Nat.mul_le_mul_left 3 ((Nat.sub_le _ _).trans h))

end CubicHP.TransferSize
