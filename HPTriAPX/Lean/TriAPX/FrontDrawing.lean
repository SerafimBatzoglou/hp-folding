module
public import TriAPX.FrontScene

/-! Extend a third-sector drawing, with its chosen releases, to
a fold of the complete word. The score loss does not increase. -/
@[expose] public section
namespace TriAPX.DiskLabels.Layout.Drawing
open Slots
variable {k : ℕ} {D : DiskLabels} {C : Catalog D} {α : Type} [Fintype α] [DecidableEq α]
  {L : Layout C α} (A : L.Drawing) (S : GuardScale k) (V : S.core.Crown) (e : V.path = A.path)

private theorem shiftDisk (X Y Z : Route) (d n m : ℕ) (t : ℤ) {z : Site}
    (hm : m = d+n) (shift : ∀ s : ℤ, 0 ≤ s → X.atTime ((d : ℤ)+s) = Y.atTime s)
    (eq : Y = Z) (ht : 0 ≤ t) (read : Z.atTime ((n : ℤ)+t) = z) :
    X.atTime ((m : ℤ)+t) = z := by
  rw [hm,Nat.cast_add,add_assoc,shift _ (by omega),eq]
  exact read

def extend : (L.addFrames S).Drawing where
  path := S.path V
  outer := S.traces V (e.symm ▸ A.outer : L.outer.Traces V.path Finset.univ)
  disks := A.disks
  released := A.released
  fits x h t l u := by
    exact shiftDisk (S.path V) V.path A.path S.span (L.start x) ((L.addFrames S).start x) t
      rfl (S.suffixAt V) e l (A.fits x h t l u)

include e

theorem extended_loss :
    ceiling (L.addFrames S).host.word ≤
      ((S.free V).fold (L.addFrames S).host).score + releaseRate D.bound*A.released.card :=
  (A.extend S V e).attained (S.free V)

theorem extended_full (ok : A.released = ∅) :
    ((S.free V).fold (L.addFrames S).host).score = ceiling (L.addFrames S).host.word ∧
    optimum (L.addFrames S).host.word = ceiling (L.addFrames S).host.word :=
  (A.extend S V e).full (S.free V) ok

end TriAPX.DiskLabels.Layout.Drawing
