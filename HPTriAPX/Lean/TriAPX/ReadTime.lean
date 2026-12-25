module
public import TriAPX.AnswerTime

/-! Recover a source solution as soon as we can read the triangular
assignment. No hypothesis on the quality of the fold is used here. -/
@[expose] public section
namespace TriAPX.Transfer
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Ratios Source.Ternary
open CubicHP.Amplify CubicHP.Normalize Program
variable {T : Task} (A : T.Approximation) (H : Hardware T)

variable {U : Type} {x : U → Tape} (g : U → Factor × T.Input)
    (f : ∀ u, Fold (word A H (g u).1 (g u).2))
    (src : Fast (fun u => (g u).1) x (fun u => given T.enc (g u)))
    (d : Reading (fun u => (g u).1) x (fun u => gap.result (tests A H (g u)) (f u)))
include src d

theorem choicesTime :
    Candidates (fun u => (g u).1) x (fun u => Source.Family.choices
      (positive A (g u).1) (H.family A (g u).1 (g u).2) (f u)) := by
  have t := (familyTime A H).pull src
  refine nested t.levels (t.copies gap) (fun u =>
    Source.Family.answer (positive A (g u).1) (H.family A (g u).1 (g u).2) (f u)) ?_
  intro W l z i j a b c
  exact answerTime A H (fun w => g (l w)) (fun w => f (l w)) i j (a.trans (src.pull l)) (d.pull a) b c

theorem readTime :
    Fast (fun u => (g u).1) x (fun u => binary (read A H (g u).1 (g u).2 (f u))) :=
  select_fast A (i := fun u => (g u).2) src.second (choicesTime A H g f src d)

end TriAPX.Transfer
