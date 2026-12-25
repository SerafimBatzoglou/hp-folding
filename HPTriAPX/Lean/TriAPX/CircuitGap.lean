module
public import TriAPX.TernaryGap

/-! A fixed-gap instance and total input extraction for every
Boolean circuit on the binary alphabet of the source machine. -/
@[expose] public section
namespace TriAPX.Source.Decision
open Ternary
variable {n : ℕ} (C : CubicHP.Amplify.Circuit n)

def sat := ∃ x, C.run x = true
def target := word C.compile.problem

def extract (f : Fold (target C)) := C.compile.values (decode C.compile.problem f)

theorem equivalent : sat C ↔ C.compile.problem.Sat := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,g,_⟩ := C.complete x h
    exact ⟨y,g⟩
  rintro ⟨y,g⟩
  exact ⟨_,C.sound y g⟩

theorem gapAtCeiling :
    1 < gap.K ∧ Isolated (target C) ∧ 0 < ceiling (target C) ∧
    (sat C → optimum (target C) = ceiling (target C)) ∧
    (¬ sat C → gap.K*optimum (target C) ≤ (gap.K-1)*ceiling (target C)) := by
  obtain ⟨large,iso,pos,yes,no⟩ := separation C.compile.problem
  exact ⟨large,iso,pos,fun h => yes ((equivalent C).mp h),
    fun h => (no (mt (equivalent C).mpr h)).2.2⟩

theorem witness (f : Fold (target C)) (h : highScore f gap.K) :
    C.run (extract C f) = true :=
  C.sound _ (solution C.compile.problem f h)

theorem test (f : Fold (target C)) (near : Approx f 1 gap.K) :
    highScore f gap.K ↔ sat C :=
  (decideSat C.compile.problem f near).trans (equivalent C).symm

end TriAPX.Source.Decision
