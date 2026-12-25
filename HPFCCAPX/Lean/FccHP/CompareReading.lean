module

public import FccHP.CompareHonest

/-! Average over the dedicated copies with no denominator depending on a vertex frequency. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

variable (S : Source V A m N)

variable [DecidableEq V] [DecidableEq A] (H : Channel A)

variable (M : Menu A) (w : Assignment A m N t)

def labels := decode (motion S) (reports w) M

omit [DecidableEq A] in
theorem compare_rate :
    rate (checkGraph S H t) w = avg (fun k : Marker m N =>
      avg (error (motion S) (reports w) (reserved k) (S.read k.1) (raw H w k.1))) := by
  rw [rate_formula,avg_prod]
  apply congrArg avg
  funext k
  apply congrArg avg
  funext z
  simp [passes_check,error,Table.err]

theorem copy_error [Fintype A] (pos : 0 < t) :
    diff (seen S (labels S M w)) (repeatBits m (raw H w)) ≤
      Fintype.card A * rate (checkGraph S H t) w := by
  rw [compare_rate,← avg_scale]
  exact avg_le (fun k => mismatch (motion S) (reports w) M pos (reserved k) (S.read k.1)
    (raw H w k.1))

def previous := project S M (labels S M w)

theorem raw_error [Fintype A] [Fintype V] (pos : 0 < t) (h : 0 < N) (le : N ≤ m) :
    diff (bits S (previous S M w)) (raw H w) ≤
      Normalize.factor * rate (graph S) (labels S M w) +
        Fintype.card A * rate (checkGraph S H t) w := by
  rw [← repeat_diff m]
  exact (triangle _ _ _).trans
    (add_le_add (marker_cost S M (labels S M w) h le) (copy_error S H M w pos))

end FccHP.Compare
