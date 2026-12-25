module

public import CubicHP.StackLevels

/-! The inverse searches finitely many intervals on each request with one uniform program. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Ratios Polynomial

/-- For a fixed request there are only finitely many search visits. This
    affects the bound alone, and leaves the program independent of the request. -/
theorem Fast.visit {U : Type} {n : U → ℕ} {x y : Visit n → Tape} (h : Fast id x y) :
    Fast (tag id n) x y := by
  obtain ⟨p,a⟩ := h
  choose P run using a
  refine ⟨p,fun r => ?_⟩
  let b (i : Fin (n r+1)) := (P ⟨r,i⟩).eval (x ⟨r,i⟩).length
  refine ⟨C (Finset.univ.sup b),?_⟩
  rintro ⟨u,i⟩ e
  change u = r at e
  subst u
  rw [eval_C]
  exact (run _ _ rfl).weaken (Finset.le_sup (f := b) (Finset.mem_univ i))

theorem bucket_fast {U : Type} {x : U → Tape} {y : U → ℚ}
    (t : Fraction x y) (q d A : ℕ) :
    Count id x (fun u => bucket (Ratios.levels q d A) (y u)) := by
  let n := fun u => ⌊y u⌋₊
  let h := Ratios.levels q d A
  have j : Count id (seek x n) (fun v => v.2.val + 1) :=
    Fast.snd id (fun v : Visit n => x v.1) (fun v => unary (v.2.val+1))
  have s : Count (tag id n) (seek x n) (fun v => h (v.2.val+1)) :=
    Fast.visit (n := n) (levels_fast j q d A)
  have cmp := s.le (t.floor.onSeek n)
  have test : Fast (tag id n) (seek x n)
      (fun v => [decide ((h (v.2.val+1) : ℚ) ≤ y v.1)]) := by
    apply cmp.congr
    intro v
    simp only [Nat.le_floor_iff (t.nonneg v.1)]
  exact t.floor.greatest (fun u i => (h i : ℚ) ≤ y u) test

end CubicHP.Machine.Stack
