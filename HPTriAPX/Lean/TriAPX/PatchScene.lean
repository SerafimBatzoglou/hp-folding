module
public import TriAPX.PatchHost

/-! Read all 6k triples from six time intervals. The same lattice
map is used on both rows of each patch, including the reversed B. -/
@[expose] public section
namespace TriAPX.Patch.Schedule
open Finset Slots Triples
variable {k : ℕ} {M : Schedule k} {P : Route}

structure Scene (M : Schedule k) (P : Route) where
  length : (M.s : ℤ) = P.len
  put : Fin 3 → Site → Site
  inj : ∀ d, Function.Injective (put d)
  step : ∀ d x y, Adj x y → Adj (put d x) (put d y)
  read : ∀ d b t, 0 ≤ t → t ≤ (line d).time k →
    P.atTime ((M.start d (side d b) : ℤ)+t) =
      put d (((line d).row b (side d b) k).atTime t)

namespace Scene
variable (V : M.Scene P)

def place (a : Id k) (z : Site) := V.put a.1 (z + (line a.1).shift a.2)

theorem read_strip (d : Fin 3) (i : Fin k) (b : Bool) (t : ℤ)
    (l : 0 ≤ t) (u : t ≤ Strip.steps ((line d).label i)) :
    P.atTime ((M.atRow d (side d b) i : ℤ)-1+t) =
      V.place (d,i) (Strip.walk ((line d).label i) b (if side d b then !b else b) t) := by
  have m := margin d (side d b) i
  have s : ((text d k).s : ℤ) = (line d).time k := (line d).size k
  have g : (text d k).tag i = (line d).label i := rfl
  rw [g] at m
  have h := (line d).trace b (side d b) k i t l u
  unfold Strip.steps at u
  rw [atRow,Nat.cast_add,add_sub_assoc,add_assoc,V.read d b _ (by omega) (by omega)]
  exact congrArg (V.put d) h

def traces : M.table.Traces P univ where
  length := V.length
  place := V.place
  unique a _ := fun _ _ e => add_right_cancel (V.inj a.1 e)
  step a _ x y g := V.step a.1 _ _ (by rw [Adj,add_sub_add_right_eq_sub]; exact g)
  rev a b := if side a.1 b then !b else b
  first := by
    rintro ⟨d,i⟩ _ b
    exact Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (M.range d (side d b) i).1)
  last := by
    rintro ⟨d,i⟩ _ b
    exact Nat.succ_le_of_lt ((M.range d (side d b) i).2.trans_le (M.room _ _))
  trace := by
    rintro ⟨d,i⟩ _ b
    exact V.read_strip d i b

end Scene

namespace Space
variable {D : DiskLabels} {C : D.Catalog} {α : Type} [Fintype α]
  {L : DiskLabels.Layout C α} (H : M.Space L) (A : L.Drawing) (V : M.Scene A.path)

def drawing : H.layout.Drawing where
  path := A.path
  outer := H.overlay.traces V.traces A.outer
  disks := A.disks
  released := A.released
  fits := A.fits

variable [DecidableEq α] (S : GuardScale k) (R : S.core.Crown) (e : R.path = A.path)
include V e

theorem loss :
    ceiling (H.full S).host.word ≤
      ((S.free R).fold (H.full S).host).score + releaseRate D.bound*A.released.card :=
  (H.drawing A V).extended_loss S R e

theorem optimum_eq (ok : A.released = ∅) :
    optimum (H.full S).host.word = ceiling (H.full S).host.word :=
  ((H.drawing A V).extended_full S R e ok).2

end Space
end TriAPX.Patch.Schedule
