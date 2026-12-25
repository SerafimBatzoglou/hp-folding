module

public import SquareFold.CutSixtyFour
public import SquareFold.Final61

/-! The final 30-by-30 calculation and the first complete middle proof. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Circle

theorem sixtyOne : Middle.Last61 := Middle.FinalScan.both

theorem all_middle : comparison.Middle :=
  comparison_middle sixtyOne sixtyFour

theorem from61 (w : Word) (h : 61 ≤ budget w) : Witness w :=
  remaining_middle sixtyOne sixtyFour w h

theorem timed_short {B : ℕ} (h : Short.Through B) :
    Within (fun w => budget w ≤ B ∨ 61 ≤ budget w) :=
  timed_middle sixtyOne sixtyFour h

theorem timed37_61 : Within (fun w => budget w ≤ 37 ∨ 61 ≤ budget w) :=
  timed_short Short.through37

theorem from_witnesses (h : ∀ w, budget w ≤ 60 → Witness w) : Certified :=
  certified_of_comparisons sixtyOne sixtyFour h

theorem from_short (h : Short.Through 60) : Certified :=
  certified_of_tables sixtyOne sixtyFour h

theorem from_scores (h : Short.Scores) : Certified :=
  from_short (Short.cover h)

end SquareFold.Sweep
