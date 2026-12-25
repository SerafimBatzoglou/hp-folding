import TriAPX
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! A second axiom check, restricted to the combined theorem. Traverse
the types and proof terms directly, with no imported axiom summaries.
Also check that the specific machine and lattice definitions are reachable.
This command is a test and is never imported by the theorem. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let mut todo := [``TriAPX.hardness]
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  let mut here : Nat := 0
  let mut companion : Nat := 0
  let mut total : Nat := 0
  while let a :: rest := todo do
    todo := rest
    if seen.contains a then continue
    seen := seen.insert a
    total := total + 1
    let some info := kernel.find? a | throwError m!"Missing declaration {a}"
    if let .axiomInfo _ := info then
      unless [``propext,``Quot.sound,``Classical.choice].contains a do
        throwError m!"Unexpected axiom {a}"
      axs := axs.insert a
    if let some i := env.getModuleIdxFor? a then
      let modName := env.header.moduleNames[i.toNat]!
      if (`TriAPX).isPrefixOf modName then here := here + 1
      if (`CubicHP).isPrefixOf modName then companion := companion + 1
    for d in info.getUsedConstantsAsSet do
      unless seen.contains d do todo := d :: todo
  logInfo m!"Reached {total} constants including {here} triangular and {companion} companion declarations. Axioms {axs.toList}."
  for a in [``TriAPX.Binary.apxHard, ``TriAPX.Decision.fixedGap,
      ``TriAPX.Binary.unrestricted, ``TriAPX.Fold.contacts, ``TriAPX.dirs,
      ``TriAPX.Binary.decode, ``TriAPX.Program.decoderTime,
      ``TriAPX.Source.exactRecovery, ``TriAPX.Binary.targetFast,
      ``TriAPX.Binary.solutionFast, ``CubicHP.Machine.Task.Approximation,
      ``NPComplete.CookLevin.InNP, ``NPComplete.CookLevin.TM0ComputableInPolyTime,
      ``NPComplete.CookLevin.MachineOutputsInTime] do
    unless seen.contains a do throwError m!"Missing dependency {a}"
