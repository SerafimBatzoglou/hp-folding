module

public import SquareHP.Leg
public import SquareHP.Exit

/-! First hits for any fixed bearing of a retained mobile leg.
    Use both ends of the very same backbone interval. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) (f : Fold P.word)

def Faces (j : ℕ) (v : Site) (t : ℕ) :=
  supDist (P.origin f 10 j) (f.atTime t) = P.reading j ∧
    OpenSide v (P.origin f 10 j) (f.atTime t) (P.reading j)

def Within (j : ℕ) (t : ℕ) :=
  supDist (P.origin f 10 j) (f.atTime t) < P.reading j

namespace Leg
variable {P f} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {h : Program.Block 10} {j : ℕ} (L : P.Leg f low h j)
  (S : P.Scaled) {v : Site}
  (B : Bearing (P.origin f 10 j) (P.origin f 10 (j+1)) v (P.flight 10 j) P.drift)
include L

theorem path {t : ℕ} (a : P.originTime 10 j ≤ t) (b : t ≤ P.originTime 10 (j+1)) :
    Box.dist (P.origin f 10 j) (f.atTime t) + Box.dist (f.atTime t) (P.origin f 10 (j+1)) ≤
      P.flight 10 j := by
  have z := f.point_budget a b L.times.2.1
  rw [L.times.2.2] at z
  exact z

include S B

theorem outgoing :
    ∃ t, P.originTime 10 j < t ∧ t < P.originTime 10 (j+1) ∧
      P.Faces f j v t ∧ ∀ i, P.originTime 10 j ≤ i → i < t → P.Within f j i := by
  have small := (S.reading_bounds L.first.valid).1
  obtain ⟨t,a,b,eq,c⟩ := f.first_out L.times.1.le L.times.2.1
    (lt_of_le_of_lt P.drift_limit.1 small) (L.outside S).1
  exact ⟨t,a,b,⟨eq,B.side small (L.path a.le b.le) eq⟩,c⟩

theorem incoming :
    ∃ t, P.originTime 10 j < t ∧ t < P.originTime 10 (j+1) ∧
      P.Faces f (j+1) (-v) t ∧ ∀ i, t < i → i ≤ P.originTime 10 (j+1) → P.Within f (j+1) i := by
  have small := (S.reading_bounds L.last.valid).1
  obtain ⟨t,a,b,eq,c⟩ := f.last_in L.times.1.le L.times.2.1
    (lt_of_le_of_lt P.drift_limit.1 small) (L.outside S).2
  have travel := L.path a.le b.le
  rw [Box.dist_comm (P.origin f 10 j),Box.dist_comm (f.atTime t) (P.origin f 10 (j+1)),
    add_comm] at travel
  exact ⟨t,a,b,⟨eq,B.reverse.side small travel eq⟩,c⟩

end Leg
end SquareHP.Rails.Size.Plan
