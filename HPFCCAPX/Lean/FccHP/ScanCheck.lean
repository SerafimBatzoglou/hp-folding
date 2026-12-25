module

public import FccHP.ScanScore

/-! Rescanning the enclosed steps computes exactly the score or rejection on every string pair. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data} {i j k : ℕ}

def evaluate (u a : Data) : Option ℕ :=
  if a.length = (u.length-1)*4 ∧ distinct u.length a then
    some (pairs u.length u a)
  else none

theorem exact_eval (u a : Data) : evaluate u a = check u a := by
  let w := Format.word u
  have len : u.length = w.length := by simp [w,Format.word]
  have e : check u a = (Format.get (size w) a).bind (verify w) := rfl
  rw [e,evaluate,len]
  by_cases b : a.length = size w
  · let f : Bits (size w) := fun i => a.get (i.cast b.symm)
    have v : Format.get (size w) a = some f := dite_eq_left b
    rw [v,(get_iff _ _).mp v,Option.bind_some,verify]
    by_cases h : Valid (StepCode.parse w f)
    · have hp := pairs_eq f h
      have z : letters w = u := letters_word u
      rw [z] at hp
      rw [dite_eq_left h,ite_eq_left ⟨List.length_ofFn,(distinct_iff f).mpr h⟩,hp]
    rw [dite_eq_right h,ite_eq_right (fun e => h ((distinct_iff f).mp e.2))]
  have z : Format.get (size w) a = none := dite_eq_right b
  rw [z,ite_eq_right (fun e => b e.1)]
  rfl

theorem pairs_bound (n : ℕ) (u a : Data) : pairs n u a ≤ n*n := by
  have r (i : Fin n) (_ : i ∈ Finset.univ) :
      (∑ j : Fin n, if mark u a i.val j.val then 1 else 0) ≤ n := by
    have h (j : Fin n) (_ : j ∈ Finset.univ) :
        (if mark u a i.val j.val then 1 else 0) ≤ (1:ℕ) := by split <;> decide
    simpa using Finset.sum_le_sum h
  simpa [pairs] using Finset.sum_le_sum r

end FccHP.Scan
