module
public import TriAPX.PatchPlaced

/-! Differences of full word indices agree with the four gaps of
the schedule. The offset cancels even in the presence of padding. -/
@[expose] public section
namespace TriAPX.Patch.Schedule
variable {k : ℕ} (M : Schedule k)

def X := (M.b : ℤ) - (M.a+(text 0 k).s : ℕ)
def G := (M.ar : ℤ) - (M.b+(text 1 k).s : ℕ)
def Y₁ := (M.pr : ℤ) - (M.ar+(text 0 k).s : ℕ)
def Y₂ := (M.br : ℤ) - (M.pr+(text 2 k).s : ℕ)

namespace Placed
variable {M} {α : Type} [Fintype α] {B : Triples α} (U : M.Placed B)

theorem entry : U.three.P.early.lo.val = U.I.lo.val+M.p := (U.times 2 false).1

theorem gaps : U.three.X = M.X ∧ U.three.G = M.G ∧
    U.three.Y₁ = M.Y₁ ∧ U.three.Y₂ = M.Y₂ := by
  have h (d c : Fin 3) (v t : Bool) :
      ((U.row d v).lo.val : ℤ) - (U.row c t).hi.val =
      (M.start d v : ℤ)-M.finish c t := by
    rw [(U.times d v).1,(U.times c t).2]
    omega
  exact ⟨h 1 0 false false,h 0 1 true false,h 2 0 true true,h 1 2 true true⟩

end Placed
end TriAPX.Patch.Schedule
