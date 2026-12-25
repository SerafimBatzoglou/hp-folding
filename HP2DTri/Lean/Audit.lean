import Ratio
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

/-! Inspect all declarations (including implementation details) in every
local library module. Fail if a source file is omitted from the root. -/

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`Ratio).isPrefixOf mod then
      mods := mods.insert mod
      count := count + 1
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError m!"Unapproved axiom {ax} for {name} in {mod}"
  for e in ← (System.FilePath.mk "Ratio").readDir do
    if e.path.extension == some "lean" then
      let some stem := e.path.fileStem | throwError "Missing stem"
      unless mods.contains (.str `Ratio stem) do
        throwError m!"Missing module {e.path} in audit"
  for e in ← (System.FilePath.mk "Ratio/Generated").readDir do
    if e.path.extension == some "lean" then
      let some stem := e.path.fileStem | throwError "Missing stem"
      unless mods.contains (.str `Ratio.Generated stem) do
        throwError m!"Missing certificate module {e.path} in audit"
  logInfo m!"Audited {count} declarations in {mods.toList.length} modules"

#print axioms Ratio.Fold.conflict_gaps
#print axioms Ratio.Profiles.universal
#print axioms Ratio.via_profiles
#check Ratio.TwoThirds
#print axioms Ratio.Fold.upper_bound
#print axioms Ratio.verified_table
#print axioms Ratio.route_spec
#print axioms Ratio.Graph.Physical.realize
#print axioms Ratio.Plan.backward
#print axioms Ratio.Catalog.valid
#print axioms Ratio.Window.test_ok
#print axioms Ratio.Cost.Reads.parseTime
#print axioms Ratio.Cost.Gaps.thread
#print axioms Ratio.Machine.Stack.Fast.poly

#print axioms Ratio.Walk.moves
#print axioms Ratio.Cost.Parsed.fixed
#print axioms Ratio.Cost.Emit.backward
#print axioms Ratio.Policy.render_time
#print axioms Ratio.Profiles.selected
#print axioms Ratio.Cost.Solution.allWords
#print axioms Ratio.Policy.Sufficient.compile
#print axioms Ratio.compile_profiles
#check Ratio.compile_profiles
#print axioms Ratio.Pack.ready
#print axioms Ratio.Pack.lift
#print axioms Ratio.Pack.geometry
#print axioms Ratio.Lanes.bit_meets
#print axioms Ratio.Lanes.network_ok
#print axioms Ratio.Pack.mobile_suffices
#check Ratio.Pack.mobile_suffices
#print axioms Ratio.Lanes.certificateA
#print axioms Ratio.Lanes.all_lengths
#print axioms Ratio.Lanes.remains
#check Ratio.Lanes.remains
#print axioms Ratio.large_unconditional
#print Ratio.LargeResult
#print Ratio.Large
#print axioms Ratio.Pack.case_plan
#print axioms Ratio.Band.Links.Checked.advance
#print axioms Ratio.Prefix.sound
#print axioms Ratio.Band.Rules.Valid.advance
#print axioms Ratio.Band.exact_of_71
#check Ratio.Band.exact_of_71
#print axioms Ratio.output_score
#print axioms Ratio.Band.path_ok
#print axioms Ratio.Band.complete71
#print axioms Ratio.certificateB
#print axioms Ratio.twoThirds
#print axioms Ratio.t13
#check Ratio.twoThirds
#check Ratio.t13
#print Ratio.Timed
#print Ratio.TwoThirds
#print Ratio.Guarantee
