import Review.Solution
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Extra checks on the two solution roots, independent of Comparator. -/
open Lean Elab Command
set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `Review.Challenge then
    throwError "solution imported the challenge"
  for (root,original) in [(``HPReview.target, ``CubicHP.Machine.unrestricted_cubic_hp_certificate),
      (``HPReview.reduction, ``CubicHP.Machine.unrestricted_walk_transfer)] do
    let mut todo := [root]
    let mut seen := NameSet.empty
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      let some ix := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[ix.toNat]!
      unless (`Review).isPrefixOf m || (`CubicHP).isPrefixOf m do continue
      let some d := env.checked.get.find? n | throwError m!"missing declaration {n}"
      seen := seen.insert n
      for a in d.getUsedConstantsAsSet do
        todo := a :: todo
    unless seen.contains original do throwError m!"{original} missing from proof of {root}"
    let axs ← Lean.collectAxioms root
    for a in axs do
      unless [``propext,``Classical.choice,``Quot.sound].contains a do
        throwError m!"unexpected axiom {a} in {root}"
    logInfo m!"{root} reaches {original}. Axioms {axs}"
