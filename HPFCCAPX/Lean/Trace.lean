import FccHP
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! A second axiom check on the main result. Traverse the kernel declarations
directly, without using the precomputed axiom lists of imported modules. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let mut todo := [``FccHP.fcc_certified]
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := kernel.find? n | throwError m!"Missing dependency {n}"
    if let some k := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[k.toNat]!
      if (`FccHP).isPrefixOf modName then
        modules := modules.insert modName
        count := count + 1
    if let .axiomInfo _ := info then
      unless [``propext,``Classical.choice,``Quot.sound].contains n do
        throwError m!"Unapproved axiom {n} reachable from fcc_certified"
      axioms := axioms.insert n
    for c in info.getUsedConstantsAsSet do
      unless seen.contains c do todo := c :: todo
  for n in [``FccHP.apx_hard,``FccHP.Machine.fcc,``FccHP.Source.Algorithm.finite,
      ``FccHP.ProjectCost.realize,``FccHP.Effective.effective,
      ``FccHP.Fold.nearby_parallel,``FccHP.Fold.compare_packets,``FccHP.Tripartite.graph_family,
      ``FccHP.Protect.receive_send,``FccHP.PolyCost.encoder,``FccHP.Physical.actual,
      ``FccHP.CorrectCost.correction,``FccHP.ProjectCost.projection] do
    unless seen.contains n do throwError m!"Expected dependency {n} missing"
  logInfo m!"Reached {seen.toList.length} declarations, including {count} local declarations in {modules.toList.length} local modules. Axioms {axioms.toList}."
