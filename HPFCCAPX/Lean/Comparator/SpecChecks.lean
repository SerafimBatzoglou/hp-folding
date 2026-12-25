import FCCSpec

/-! Regression checks on the trusted specification alone. The origin is deliberately absent. -/
namespace FCCSpec
private def tri (i : Fin 3) : Site :=
  if i.val = 0 then (4,-3,1) else if i.val = 1 then (5,-2,1) else (5,-3,2)

private def hph : Bits := [true,false,true]
private def steps : Bits := [false,false,false,false, false,true,false,true]

example : Legal hph tri := by
  refine ⟨?_,?_⟩
  · intro i j
    exact (show ∀ i j : Fin 3, tri i = tri j → i = j by decide +kernel) i j
  · decide +kernel

example : Represents hph steps tri := by unfold Represents; decide +kernel

-- The closing edge is a single non-backbone contact even when all three are H.
example : contacts hph tri = 1 := by decide +kernel
example : contacts [true,true,true] tri = 1 := by decide +kernel
example : contacts [false,true,true] tri = 0 := by decide +kernel

example : ¬ Represents hph (steps ++ [false]) tri := by
  intro h
  exact (by decide : (steps ++ [false]).length ≠ (hph.length-1)*4) h.1

example : ¬ Represents hph (List.replicate 8 true) tri := by
  intro h
  have t := h.2 ⟨0,by decide⟩ ⟨1,by decide⟩ rfl
  exact (by decide : tri 1 - tri 0 ≠ direction (block (List.replicate 8 true) 0)) t

example : ¬ Legal hph (fun _ => (0,0,0)) := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 2) (h.1 (a₁ := ⟨0,by decide⟩) (a₂ := ⟨2,by decide⟩) rfl)

example : sourceCode none ≠ sourceCode (some 0) := by decide +kernel
example : scoreCode none ≠ scoreCode (some 0) := by decide +kernel
end FCCSpec
