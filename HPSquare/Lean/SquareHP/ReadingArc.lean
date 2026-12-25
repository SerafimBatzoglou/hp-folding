module

public import SquareHP.Reading

/-! The cut through an interior origin. Its endpoints are on open
    sides and all four central attachments are strictly between them. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) (f : Fold P.word)

structure ReadingArc (j : ℕ) (v w : Site) (a b : ℕ) : Prop where
  start : a < P.originTime 10 j
  stop : P.originTime 10 j < b
  valid : b < P.word.length
  enter : P.Faces f j (-v) a
  leave : P.Faces f j w b
  inner : ∀ t, a < t → t < b → P.Within f j t

variable {P f} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {h : Program.Block 10} {j : ℕ} {v w : Site}

theorem Leg.read_arc (L : P.Leg f low h j) (R : P.Leg f low h (j+1)) (S : P.Scaled)
    (u : Bearing (P.origin f 10 j) (P.origin f 10 (j+1)) v (P.flight 10 j) P.drift)
    (z : Bearing (P.origin f 10 (j+1)) (P.origin f 10 (j+1+1)) w (P.flight 10 (j+1)) P.drift) :
    ∃ a b, P.originTime 10 j < a ∧ b < P.originTime 10 (j+1+1) ∧
      P.ReadingArc f (j+1) v w a b := by
  obtain ⟨a,l₁,r₁,i,pre⟩ := L.incoming S u
  obtain ⟨b,l₂,r₂,o,post⟩ := R.outgoing S z
  refine ⟨a,b,l₁,r₂,r₁,l₂,r₂.trans R.times.2.1,i,o,?_⟩
  intro t m n
  rcases le_total t (P.originTime 10 (j+1)) with le|le
  · exact pre t m le
  · exact post t le n

namespace ReadingArc
variable {a b : ℕ} (A : P.ReadingArc f j v w a b)
include A

theorem enough : (P.originTime 10 j:ℤ) + P.reading j ≤ (b:ℤ) := by
  have d := (supDist_le (P.origin f 10 j) (f.atTime b)).trans (f.time_distance A.stop.le A.valid)
  rw [A.leave.1] at d
  have := A.stop
  omega

theorem attachment (S : P.Scaled) (C : P.Cluster f low h j) (s : Signs) {t : ℕ}
    (m : betweenTimes (P.program.trackAt f low h (P.ordinal f low h j s) (10+2))
      (P.program.trackAt f low h (P.ordinal f low h j s+1) (10+2)) t) :
    a < t ∧ t < b ∧ P.Within f j t := by
  obtain ⟨x,y,_⟩ := (C.trigger s).attachment m
  have := (S.reading_bounds C.valid).2.1
  have := A.enough
  have left := A.start.trans_le x
  have right : t < b := by omega
  exact ⟨left,right,A.inner t left right⟩

end ReadingArc
end SquareHP.Rails.Size.Plan
