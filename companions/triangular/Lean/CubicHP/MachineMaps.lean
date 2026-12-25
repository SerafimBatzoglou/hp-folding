module

public import CubicHP.MachineTask

/-! A precise deterministic PTAS reduction target with uniform machines and separate fixed-ratio bounds. -/
@[expose] public section
namespace CubicHP.Machine

open NPComplete.CookLevin BinarySource Ratios

def hp : Task where
  valid _ := True
  feasible s := (Direction.hp s).feasible
  value s := (Direction.hp s).value
  maximize := true

/-- A reduction to unrestricted HP. Every binary instance word is valid. -/
structure Maps (T : Task) where
  ratio : Factor ≃o Factor
  target : Factor → T.Input → Candidate
  solution : Factor → T.Input → Candidate → Candidate

namespace Maps
variable {T : Task} (F : Maps T)

structure Correct : Prop where
  feasible : ∀ r x y, (Direction.hp (F.target r x)).feasible y = true →
    T.feasible x.val (F.solution r x y) = true
  close : ∀ r x y, meets (Direction.hp (F.target r x)) (F.ratio r) y →
    meets (T.instanceAt x (F.solution r x y)) r (F.solution r x y)

structure Effective : Prop where
  ratio : Computes request request F.ratio
  inverse : Computes request request F.ratio.symm
  target : Computes (fun z : Factor × T.Input => pairBits (request z.1) (T.enc z.2))
    binary (fun z => F.target z.1 z.2)
  solution : Computes (fun z : Factor × T.Query => pairBits (request z.1) (T.pair z.2))
    binary (fun z => F.solution z.1 z.2.1 z.2.2)
  target_time : ∀ r, Poly T.enc binary (F.target r)
  solution_time : ∀ r, Poly T.pair binary (fun z => F.solution r z.1 z.2)

end Maps

def APXHard : Prop :=
  ∀ T : Task, T.Approximation → ∃ F : Maps T, F.Correct ∧ F.Effective

end CubicHP.Machine
