import CubicHP
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Traverse local proof terms from the public certificate. This inspection
    supplements the full axiom audit and the fresh kernel replay. -/
open Lean Elab Command
set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let mut seen := NameSet.empty
  let mut mods := NameSet.empty
  let mut todo := [``CubicHP.Machine.unrestricted_cubic_hp_certificate,
    ``CubicHP.Machine.unrestricted_walk_transfer]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`CubicHP).isPrefixOf m do continue
    let some d := env.checked.get.find? n | throwError m!"unavailable {n}"
    seen := seen.insert n
    mods := mods.insert m
    for a in d.getUsedConstantsAsSet do
      todo := a :: todo
  logInfo m!"Reached {seen.size} local declarations in {mods.size} modules"
  for n in [``CubicHP.Machine.unrestricted_cubic_hp_apx_hard,
      ``CubicHP.Machine.Stack.Walks.verification, ``CubicHP.Machine.Maps.Effective,
      ``CubicHP.Machine.Stack.effective, ``CubicHP.Machine.Hardware.correct,
      ``CubicHP.Machine.Stack.ratio_fast, ``CubicHP.Machine.Stack.reverse_fast,
      ``CubicHP.Machine.Stack.BinaryTower.symbols, ``CubicHP.Machine.Stack.BinaryTower.evalBits,
      ``CubicHP.Machine.Stack.Coding.expand, ``CubicHP.Machine.Stack.Weave.generate,
      ``CubicHP.Machine.Stack.Slices.recovery, ``CubicHP.Machine.Stack.Pins.of_graph_programs,
      ``CubicHP.Normalize.amplifier, ``CubicHP.Mix.family_ok, ``CubicHP.Patch.source,
      ``CubicHP.Direction.guarantee, ``CubicHP.CircuitTransfer.guarantee,
      ``CubicHP.Threshold.transfer, ``CubicHP.Tower.labels_ok, ``CubicHP.Graph.transfer,
      ``CubicHP.Graph.forward, ``CubicHP.Fold.score, ``CubicHP.Direction.decode] do
    unless seen.contains n do throwError m!"missing dependency {n}"
  for n in [``CubicHP.Alphabet.TestsFor, ``CubicHP.Code.family_exists, ``CubicHP.Tower.guarantee] do
    if seen.contains n then throwError m!"unexpected dependency {n}"
