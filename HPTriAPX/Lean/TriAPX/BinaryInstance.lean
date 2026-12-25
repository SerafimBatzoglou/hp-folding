module

public import TriAPX.DecodeMoves

/-! Adapted from the pinned CubicHP.HPInstance for triangular steps.
The binary optimization instance, including the empty word, and equality of approximation guarantees. -/
@[expose] public section
namespace TriAPX.Binary

open CubicHP.BinarySource CubicHP.Ratios

def instanceOf (w : Word) : CubicHP.Threshold.Instance Candidate where
  maximize := true
  feasible x := (decode w x).isSome
  value x := ((decode w x).map Fold.score).getD 0
  seed := encode (line w)

def bits (w : Word) : Candidate := w.map fun z => if z = .H then 1 else 0
def word (xs : Candidate) : Word := xs.map fun b => if b = 1 then .H else .P

@[simp] theorem word_bits (w : Word) : word (bits w) = w := by
  induction w with
  | nil => rfl
  | cons u w ih => cases u <;> simp [word,bits] at ih ⊢ <;> exact ih

variable {w : Word}

theorem value (f : Fold w) : (instanceOf w).value (encode f) = f.score := by
  simp [instanceOf,recovers,preserves]
theorem feasible (f : Fold w) : (instanceOf w).feasible (encode f) = true := by
  simp [instanceOf,recovers]
theorem decoded {x : Candidate} (h : (instanceOf w).feasible x = true) :
    ∃ f, decode w x = some f := Option.isSome_iff_exists.mp h
theorem bounded (w : Word) : Bounded (instanceOf w) (3*(w.length-1)) := by
  intro x h
  obtain ⟨f,hf⟩ := decoded h
  exact (feasible_size hf).le

theorem performance (r : Factor) {x : Candidate} {f : Fold w} (h : decode w x = some f) :
    meets (instanceOf w) r x ↔ Transfer.close r f := by
  have z : (instanceOf w).value x = f.score := by simp [instanceOf,h]
  constructor
  · intro ok
    obtain ⟨u,hu⟩ := best_exists w
    have e : optimum w = u.score :=
      le_antisymm (hu (best_exists w).choose) u.le_optimum
    have a := ok.2 _ (feasible u)
    rw [z,value] at a
    rw [Transfer.close,e]
    exact a
  · intro ok
    refine ⟨by simp [instanceOf,h],fun y hy => ?_⟩
    obtain ⟨g,hg⟩ := decoded hy
    have v : (instanceOf w).value y = g.score := by simp [instanceOf,hg]
    rw [z,v]
    exact le_trans (Nat.cast_le.mpr g.le_optimum) ok

end TriAPX.Binary
