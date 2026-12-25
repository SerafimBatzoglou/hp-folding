module

public import HP3D.SixRebate

/-! All row refunds and all five transverse events are covered by the induced geometric volume of the missing cut and mark sites. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

variable {ι : Type} [Fintype ι] {t : Sample} {s : ℕ}

def deleted (F : FaceRows ι t) (a : ι → Fin s) := univ.biUnion (gone F a)

theorem physical (F : FaceRows ι t) (a : ι → Fin s)
    {I : Finset ι} {next : ι → ι} (d : ∀ i ∈ I, F.level (next i)=F.level i+1)
    (p : ∀ i, Prepared (F.panel i)) (W : ℤ) :
    2*((∑ i, (refund (F.panel i).line.chunks:ℝ)) + MaskRows.credit F I next W a)
      ≤ (volume (deleted F a):ℝ) := by
  have x := account (gone F a) F.separate (fun _ => row _ _ _) d
  have y : ∑ i, 2*refund (F.panel i).line.chunks ≤ ∑ i, volume (gone F a i) :=
    sum_le_sum fun i _ => rebate (p i).done _ _
  have z : MaskRows.credit F I next W a ≤
      ∑ i ∈ I, (links (gone F a i) (gone F a (next i)):ℝ) :=
    sum_le_sum fun i e => across F a i _ (d _ e) W
  have g := Nat.cast_le (α:=ℝ) |>.mpr x
  have h := Nat.cast_le (α:=ℝ) |>.mpr y
  push_cast at g h
  rw [← mul_sum] at h
  rw [deleted]
  linarith only [g,h,z]

end Missing
end

end Tiles

end HP3D.Profile.Runs
