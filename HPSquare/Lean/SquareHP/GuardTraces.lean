module

public import SquareHP.GuardColumns

/-! Trace every step of the outer guards and glue them to the
    middle path at the two innermost H ranks. -/
@[expose] public section
namespace SquareHP.Rails.Size
open Draw

namespace Program
variable {s : Size} (B : s.Program)

def extendSites (R : Regions) (i : ℕ) (p : Site) :=
  (horiz s.westX 0 i p ∨ R i p) ∨ horiz B.S B.eastX i p

end Program

namespace Plan
variable {P : Plan} {v : Positions} {R : Regions} {i : ℕ}
  (d : P.program.Section i (v i) (R i)) (hi : i ≤ 20)
include d hi

theorem west_trace :
    Reads (P.program.ticks i) (P.program.extendTable v i) 0 P.size.baseLink
      (horiz P.size.westX 0 i) := by
  apply Reads.level _ _ _ (Nat.zero_le _)
  · have := P.size.span_eq
    unfold westX
    omega
  · exact fun _ _ u => P.guard_spacing hi (.inl u)
  intro k _ h
  rw [d.west_guard h]
  simp

theorem east_trace :
    Reads (P.program.ticks i) (P.program.extendTable v i) (P.size.rightLink i)
      (P.size.width i-1) (horiz P.program.S P.program.eastX i) := by
  have a := P.size.guard_ranks i
  have w := P.size.span_eq
  apply Reads.level _ _ _ a.2.2.1
  · unfold Program.eastX
    omega
  · exact fun _ l _ => P.guard_spacing hi (.inr l)
  intro k l u
  rw [d.east_guard l]
  exact Prod.ext (by dsimp only [Program.eastX]; omega) rfl

theorem row_trace :
    Reads (P.program.ticks i) (P.program.extendTable v i) 0 (P.size.width i-1)
      (P.program.extendSites R i) := by
  obtain ⟨_,h,t,_⟩ := P.size.guard_ranks i
  have time := P.program.ticks_mono i
  have mid := d.trace.retable (w := P.program.extendTable v i)
    (fun _ l u => (P.program.keep_middle v l u).symm)
  have f := (west_trace d hi).join mid (Nat.zero_le _) h.le time
    (U := fun p => horiz P.size.westX 0 i p ∨ R i p)
    (by
      intro p a b
      rw [P.program.keep_middle v le_rfl h.le,d.start]
      exact Prod.ext (le_antisymm a.2.2 (d.width p b).1) a.1)
    (fun _ => Or.inl) (fun _ => Or.inr)
  apply f.join (east_trace d hi) (Nat.zero_le _) t time _ (fun _ => Or.inl) (fun _ => Or.inr)
  intro p a b
  rw [P.program.keep_middle v h.le le_rfl,d.finish]
  have bound : p.1 ≤ P.program.S := by
    rcases a with e|e
    · exact e.2.2.trans (by omega)
    exact (d.width p e).2
  exact Prod.ext (le_antisymm bound b.2.1) b.1

end Plan
end SquareHP.Rails.Size
