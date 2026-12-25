module

public import SquareHP.DeletionPairs

/-! Query the exact exceptional set used in the physical decoder. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails CubicHP.BinarySource
variable {U R : Type} {k : U → R} {x : U → Tape}

variable {A : U → Instance} {y : U → Candidate} {f : ∀ u, Fold (A u).word}

theorem Observed.repair {S : U → Scene} (d : Observed k x S) {n : U → ℕ} (a : Count k x n)
    (p : ∀ u, 0 < n u) :
    TestsSet k x (fun u => Strip.repair (n u) (S u).len (S u).rad (S u).centers
      (S u).axes (S u).Q (S u).Z (S u).error) := by
  exact Deletion.scan_fast (ok := fun u => Strip.test (S u).len (S u).rad (S u).centers
    (S u).axes (S u).Q (S u).Z (S u).error) a p
    (fun _ g _ _ _ src i j => (d.take g src).test i j)

theorem Reading.removed (d : Reading k x A y f) :
    TestsSet k x (fun u => (A u).removed (f u)) := by
  have c := Count.const k x 2
  have n := (c.mul d.data.rows).add (c.mul d.data.classes)
  have pos : ∀ u, 0 < 2*(A u).s.m + 2*(A u).s.q :=
    fun u => Nat.add_pos_right _ (Nat.mul_pos (by decide) (A u).s.pos)
  have h := d.observed.repair n pos
  dsimp only [scene] at h
  exact h

end SquareHP.Binary.IO
