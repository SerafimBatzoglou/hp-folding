module

public import SquareHP.ReadChoices

/-! The list predicate and both unconditional programs for binary recovery. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails CubicHP.BinarySource
variable {U R : Type} {k : U → R} {x : U → Tape}

variable {A : U → Instance} {y : U → Candidate} {f : ∀ u, Fold (A u).word}

namespace Reading
variable (d : Reading k x A y f)
include d

theorem choices : Choice.Ready k x (fun u => (A u).stock.F) (fun u => (A u).stock.T)
    (fun u => (A u).removed (f u))
    (fun u => (A u).stock.span ((A u).centers (f u)) ((A u).axes (f u)))
    (fun u => (A u).stock.a) := by
  refine ⟨fun _ g _ _ src idx => (d.data.take g src).frame idx,
    fun _ g _ _ src idx => (d.data.take g src).token idx,d.removed,?_⟩
  intro V g z i j src a b
  have h := d.take g src
  exact Observed.hit (B := fun v => (A (g v)).stock)
    (p := fun v => (A (g v)).centers (f (g v))) (v := fun v => (A (g v)).axes (f (g v)))
    (e := fun v => (A (g v)).error) h.observed h.data.size.eta a b

theorem select : TestsSet k x (fun u => (A u).decode (f u)) := by
  have sub : ∀ u, (A u).stock.T ⊆ Finset.range ((A u).s.m + 3*(A u).s.q) :=
    fun u _ m => Finset.mem_range.mpr ((A u).token_iff.mp m).2
  exact d.choices.read d.data.tokenEnd sub (fun u => (A u).stock.C)

end Reading

theorem list_programs : ListPrograms where
  write d := d.write
  select d h e := Reading.select ⟨d,h,e⟩

end SquareHP.Binary.IO
