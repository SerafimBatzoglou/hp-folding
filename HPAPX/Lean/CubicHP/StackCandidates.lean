module

public import CubicHP.StackBest

/-! Identify the precise candidate family for the actual decoder and remove the final selection obligation. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open BinarySource Ratios Amplify Normalize Threshold

def listFor {J n : ℕ} (p : Fin J → Circuit (bits n)) (y : Candidate) : List Candidate :=
  match Direction.decode (CircuitTransfer.target p) y with
  | none => []
  | some f => Threshold.candidates (Amplify.parts amplifier p) (Amplify.retrieve amplifier p)
      (Tower.labels (Q threshold) J) (Threshold.ready (Q threshold) 36 J).big f

theorem select_eq {J n : ℕ} (p : Fin J → Circuit (bits n)) (y : Candidate)
    (I : Instance Candidate) :
    I.select (listFor p y) = Direction.solution p I y := by
  unfold listFor Direction.solution
  cases Direction.decode (CircuitTransfer.target p) y <;> rfl

variable {T : Task} (A : T.Approximation) (H : Hardware T)

def lists (z : Factor × T.Query) := listFor (H.family A z.1 z.2.1) z.2.2

theorem from_lists (data : Candidates Prod.fst (given T.pair) (lists A H)) :
    Fast Prod.fst (given T.pair)
      (fun z => binary (Direction.solution (H.family A z.1 z.2.1) (source A z.2.1) z.2.2)) := by
  have e : Fast Prod.fst (given T.pair) (fun z => T.enc z.2.1) :=
    (Fast.refl Prod.fst (given T.pair)).second.first
  exact (select_fast A (i := fun z => z.2.1) e data).congr fun _ => congrArg binary (select_eq _ _ _)

structure Generators : Prop where
  word : Fast Prod.fst (given T.enc)
    (fun z => binary (Direction.target (H.family A z.1 z.2)))
  candidates : Candidates Prod.fst (given T.pair) (lists A H)

theorem of_generators (h : ∀ (S : Task) (B : S.Approximation), ∃ D : Hardware S, Generators B D) :
    APXHard := by
  apply of_programs
  intro S B
  obtain ⟨D,g⟩ := h S B
  exact ⟨D,g.word,from_lists B D g.candidates⟩

end CubicHP.Machine.Stack
