import CubicHP
import Lean.Replay
import Lean.Elab.Command

/-! Replay the transitive closure of the optimum theorem into an empty
Lean kernel environment. No source module or prior olean is trusted by
the receiving kernel. Replay uses the Lean kernel again. -/
open Lean

def replayTheorem (env : Lean.Environment) : IO Unit := do
    let src := env.toKernelEnv
    let goal := `CubicHP.Ratio.cubic_199_500_optimum
    let mut queue := [goal]
    let mut entries : Std.HashMap Name ConstantInfo := {}
    let mut axioms : NameSet := {}
    while !queue.isEmpty do
      let n := queue.head!
      queue := queue.tail!
      if entries.contains n then continue
      let some ci := src.find? n | throw <| IO.userError s!"Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Non-replayable {n}"
      entries := entries.insert n ci
      if let .axiomInfo _ := ci then
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throw <| IO.userError s!"Unexpected axiom {n}"
        axioms := axioms.insert n
      for dep in ci.getUsedConstantsAsSet do
        unless entries.contains dep do queue := dep :: queue
      if let .inductInfo iv := ci then
        queue := iv.all ++ iv.ctors ++ queue
    IO.println s!"Replaying {entries.size} constants for {goal}. Axioms {axioms.toList}."
    (← IO.getStdout).flush
    -- The kernel adds all four quotient constants together.
    let input := [`Quot.mk, `Quot.ind, `Quot.lift].foldl (·.erase ·) entries
    let result ← (← mkEmptyEnvironment).toKernelEnv.replay input
    for (n, ci) in entries do
      let some found := result.find? n | throw <| IO.userError s!"Lost {n}"
      unless found == ci do throw <| IO.userError s!"Different declaration {n}"
    IO.println s!"Fresh kernel replay passed for {goal} and all its dependencies."

run_cmd replayTheorem (← Lean.getEnv)
