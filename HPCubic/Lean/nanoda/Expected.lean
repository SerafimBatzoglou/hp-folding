import CubicHP.Verified
import Lean.Util.FoldConsts
import Lean.Elab.Command

/-! Compute the kernel dependency names independently of the NDJSON exporter. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let kernel := (← getEnv).toKernelEnv
  let mut queue := [``CubicHP.Ratio.cubic_199_500_optimum]
  let mut seen : NameSet := {}
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if seen.contains n then continue
    let some ci := kernel.find? n | throwError "Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unexpected declaration {n}"
    seen := seen.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do queue := dep :: queue
  let mut names := #[]
  for n in seen do
    names := names.push (n.toString false)
  IO.FS.writeFile ".lake/nanoda/kernel.txt" (String.intercalate "\n" names.toList ++ "\n")
  logInfo m!"Collected {names.size} kernel dependencies."
