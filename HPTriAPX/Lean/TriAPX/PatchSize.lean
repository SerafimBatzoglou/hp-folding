module
public import TriAPX.PatchOrder

/-! Reduce the roof metric and shortcut to a few path-length tests.
The estimate of G counts only the sweep around the rectangle. -/
@[expose] public section
namespace TriAPX.Patch
open Slots
variable {α : Type} [Fintype α] {B : Triples α} {k : ℕ} {S : GuardScale k}

theorem short (d : Fin 3) (S : GuardScale k) : ((text d k).s : ℤ) ≤ S.K := by
  have := (budget d k).2
  unfold GuardScale.K
  omega

namespace Three
variable (T : Three B k) (W : S.Window)

def sweep := W.pocket (socket 1 S).1 (socket 1 S).2

theorem sized (rim : 2*(T.X+T.Y₁+T.Y₂-6*S.R) ≤ S.E)
    (swept : (sweep W).path.len+2 ≤ T.G) : T.frame.Sized S.E S.R := by
  refine ⟨S.scales.1,S.scales.2.1,?_,?_⟩
  · rw [T.perimeter]
    have := S.ample
    have := S.reserve
    have := short 0 S
    have := short 1 S
    have := short 2 S
    omega
  rw [T.volume]
  have h : 3*S.R^2-S.E*S.R < (sweep W).path.len+1 := W.payload _ _
  omega

variable (F : S.Front B)

theorem roof (approach : F.second.I.hi.val < T.P.early.lo.val)
    (close : (T.P.early.lo.val : ℤ)-F.second.I.hi.val ≤ 4*S.K)
    (rim : 2*(T.X+T.Y₁+T.Y₂-6*S.R) ≤ S.E)
    (swept : (sweep W).path.len+2 ≤ T.G) :
    (F.roof (T.last F approach)).Sized S.E S.R := by
  apply F.sized _ (T.sized W rim swept)
  change (T.P.early.hi.val : ℤ) - F.second.I.hi.val + 1 ≤ _
  have := T.P.early.width
  have := short 2 S
  have := S.reserve
  have := S.ample
  omega

end Three
end TriAPX.Patch
