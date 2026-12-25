import Review.Encoding
import Review.Machines

namespace HPReview
open CubicHP

theorem target : targetVerified := by
  obtain ⟨v⟩ := Machine.unrestricted_cubic_hp_certificate.1
  let inputs (p : Bits × Bits) : Machine.hp.Query := (⟨p.1,trivial⟩,p.2)
  let valid (p : {p : Bits × Bits // Machine.hp.feasible p.1 p.2 = true}) :
      Machine.hp.Feasible := ⟨inputs p.val,p.property⟩
  refine ⟨fun w => ⟨asWalk (line (Direction.word w))⟩,?_,Machine.hp.feasible,Machine.hp.value,
    descriptions,?_,timings v.test inputs,timings v.score valid⟩
  · intro w f
    rw [← encodings (w := w),Direction.size]
    simp [Direction.word]
  · intro w p
    rw [← encodings (w := w)]
    exact (Direction.value (asFold (w := w) p)).trans (scores (w := w) p)

theorem reduction : hard := by
  intro S h
  obtain ⟨A⟩ := source S h
  obtain ⟨F,_,time,quality⟩ := Machine.unrestricted_walk_transfer (task S) A
  refine ⟨F.ratio,F.target,F.solution,untimed time.ratio,untimed time.inverse,
    untimed time.target,untimed time.solution,fun r =>
    ⟨timed (time.target_time r),timed (time.solution_time r),?_⟩⟩
  intro a w p y
  have q := quality r a (asFold (w := w) p)
  rw [encodings,scores] at q
  refine ⟨q.1,fun good => q.2 ?_⟩
  let f := (best_exists (Direction.word w)).choose
  have e : (optimum (Direction.word w)) = contacts w (asWalk f) := by
    rw [← scores (w := w),roundTrip]
    rfl
  rw [e]
  exact good (asWalk f)

end HPReview
