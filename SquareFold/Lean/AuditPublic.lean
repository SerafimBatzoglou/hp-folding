import SquareFold.PublicDecode

/-! These checks refer only to the Boolean formulation on the square
grid. In particular, neither a library decoder nor a particular folding
algorithm is used in the examples. -/
namespace SquareFold.Public.Tests

private def corner : Fin 4 → ℤ × ℤ := ![(0,0),(1,0),(1,1),(0,1)]

example : walk corner := by unfold walk Function.Injective; decide +kernel
example : score (fun _ => true) corner = 1 := by decide +kernel
example : score ![true,false,false,true] corner = 1 := by decide +kernel
example : score ![true,true,true,false] corner = 0 := by decide +kernel
example : instructions corner =
    [false,false,false, false,true,false, false,false,true] := by decide +kernel
example : instructions (fun i => -corner i) =
    [false,false,true, false,true,true, false,false,false] := by decide +kernel
example : ¬walk (![(0,0),(1,0),(0,0)] : Fin 3 → ℤ × ℤ) := by
  unfold walk Function.Injective
  decide +kernel
example : ¬walk (![(0,0),(1,1)] : Fin 2 → ℤ × ℤ) := by
  unfold walk Function.Injective
  decide +kernel
example : walk (![(5,8),(6,8),(7,8)] : Fin 3 → ℤ × ℤ) := by
  unfold walk Function.Injective
  decide +kernel

example : instructions (fun _ : Fin 0 => (0,0)) = [] := by decide +kernel
example : instructions (fun _ : Fin 1 => (0,0)) = [] := by decide +kernel
example : score (fun _ : Fin 0 => false) (fun _ => (0,0)) = 0 := by decide +kernel
example : score (fun _ : Fin 1 => true) (fun _ => (0,0)) = 0 := by decide +kernel
example : (69*57+199)/200 = 20 ∧ (69*58+199)/200 = 21 := by decide +kernel

example : parse [] = some [] := by decide +kernel
example : parse [false] = none := by decide +kernel
example : parse [false,false] = none := by decide +kernel
example : parse [true,false,false] = none := by decide +kernel
example : parse [false,false,false,true,true,true] = none := by decide +kernel
example : position (n := 4) [false,false,false, false,true,false, false,false,true] =
    corner := by funext i; fin_cases i <;> decide +kernel

end SquareFold.Public.Tests
