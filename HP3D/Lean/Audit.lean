import HP3D
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit every local declaration. Independently traverse the kernel dependencies of
all local declarations, including the milestones and target specification. Adapted from the FCC project. -/
open Lean Elab Command

def localMod (m : Name) : Bool := (`CubicHP).isPrefixOf m || (`FccHP).isPrefixOf m || (`HP3D).isPrefixOf m

def allowed (n : Name) := [``propext,``Classical.choice,``Quot.sound].contains n

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut localNames : List Name := []
  let mut modules : NameSet := {}
  for (n, _) in env.constants do
    let some k := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[k.toNat]!
    if localMod m then
      modules := modules.insert m
      localNames := n :: localNames
      total := total + 1
      for ax in ← Lean.collectAxioms n do
        unless allowed ax do throwError m!"Unapproved axiom {ax} in {m}, declaration {n}"
  for lib in [`FccHP,`HP3D,`CubicHP] do
    for e in ← (System.FilePath.mk lib.toString).readDir do
      if e.path.extension == some "lean" then
        let some stem := e.path.fileStem | throwError "Missing stem"
        unless modules.contains (.str lib stem) do
          throwError m!"Missing module {e.path} in audit"
  logInfo m!"Audited {total} declarations across {modules.toList.length} local modules"
  let kernel := env.toKernelEnv
  -- Keep explicit references to the milestones so a deletion or rename fails.
  -- Add all local names, including every generated range and its link proofs.
  let todo := [``HP3D.Paper.Statement,
    ``HP3D.three_quarters,
    ``HP3D.three_quarters_machine,
    ``HP3D.three_quarters_against_all,
    ``HP3D.three_quarters_optimum,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.fold1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_20,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W20.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.fold20,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.paid20,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_2,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W2.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.fold2,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_5,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W5.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.fold5,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.paid5,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_6,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W6.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.fold6,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.paid6,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1.link1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1.link36370,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup.verify_eq,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup.link,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup.Trial.original,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup.Trial.damaged,
    ``HP3D.Paper.statement_iff,
    ``HP3D.Paper.direction,
    ``HP3D.Paper.least_distance,
    ``HP3D.Paper.count,
    ``HP3D.Paper.unique_positions,
    ``HP3D.Control.halt,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W20.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W20.link1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W20.link12955,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_19,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W19.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.paid19,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.fold19,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1.shelf470,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W2.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W2.link1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W2.link3515,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1.shelf144,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_7,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W7.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.fold7,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.paid7,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W5.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W5.link1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W5.link10108,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_burst,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.full,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.finite_fold,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Affine.finite_fold,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Direct.Trial.damaged,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Direct.Trial.original,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span84,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span85,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span86,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span87,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span88,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span89,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span96,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span97,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span98,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span99,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span100,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span101,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Direct.verify_eq,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Direct.link,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W6.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W6.link1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W6.link4108,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span77,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span78,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span79,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span80,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span81,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span82,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span83,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span102,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span103,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span104,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span105,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span106,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span107,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span108,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Packet.head,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span69,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span70,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span71,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span72,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span73,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span74,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span75,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span76,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span109,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span110,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span111,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span112,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span113,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span114,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span115,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span116,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Fast.verify_eq,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Fast.link,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Fast.stream_eq,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Fast.align_eq,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span61,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span62,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span63,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span64,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span65,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span66,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span67,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span68,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span117,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span118,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span119,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span120,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span121,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span122,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span123,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span124,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span52,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span53,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span54,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span55,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span56,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span57,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span58,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span59,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span60,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span125,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span126,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span127,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span128,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span129,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span130,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span131,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span132,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span133,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W19.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W19.link1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W19.link937,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Run.Pages.verify_eq,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Run.Pages.link,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span49,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span50,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span51,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span134,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span135,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span136,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span40,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span41,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span42,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span43,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span44,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span45,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span46,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span47,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span48,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span137,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span138,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span139,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span140,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span141,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span142,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span143,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span144,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span145,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span146,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Pages.verify_eq,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Pages.link,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W7.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W7.link1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.W7.link541,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span29,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span30,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span31,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span32,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span33,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span34,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span35,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span36,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span37,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span38,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span39,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span147,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span148,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span149,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span150,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span151,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span152,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span153,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span154,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span155,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span156,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.finish,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.certified,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.link,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Span.append,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Span.single,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span18,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span19,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span20,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span21,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span22,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span23,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span24,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span25,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span26,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span27,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span28,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span157,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span158,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span159,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span160,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span161,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span162,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span163,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span164,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span165,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.exported,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.build_ok,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Replay.accept,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Replay.reject,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.sound,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.backed,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.vacant,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.combine,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.takesArch,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Test.boundary,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Test.corrupt,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.takesPair,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.accurate,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.stretched,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.takesLast,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.takesCross,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.takesUsual,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.light,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span7,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span8,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span9,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span10,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span11,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span12,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span13,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span14,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span15,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span16,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span17,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span166,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span167,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span168,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span169,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span170,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span171,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span172,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span173,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span174,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.cross,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.step,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Plan.identity,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Flex.Plan.bounded,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span0,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span2,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span3,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span4,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span5,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span6,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span175,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span176,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span177,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span178,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span179,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span180,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.link1,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.link967,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Run.link,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Run.exported,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Run.report_ok,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.closed,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Trial.verified,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Trial.rejects,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Node.sound,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Run.preserve,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Data.verified,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Verified.read,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Sheet.matching,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Tape.suffix,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Bid.transfer,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Bid.deposit,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Bid.join,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Bid.vacant,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.carry_both,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.full_width,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.cover,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.checked,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.lowered,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.maximum_safe,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.maxima,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.covered,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Sample.verified,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Record.both,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.test_ok,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.supplies,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Deposit.served,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Data.book,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.masks_ok,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Book.link,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Shape.valid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Shape.normalize,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Closed.cover,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.Supplies.step,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.transition,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Burst.invoice,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.short_both,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.zero22,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.zero40,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Fund.repeat,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.wallet_move,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.row_paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.eight,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Covers.run,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Schedule.verified,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.AtCut.step,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.Stock.longer,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Affine.Invoice.local_charge,
    ``HP3D.Profile.Compact.FullG.complete,
    ``HP3D.Profile.Compact.FullG.pairs,
    ``HP3D.Profile.Compact.FullGEnd.lower,
    ``HP3D.Profile.Compact.Scan.after_acdefg,
    ``HP3D.Profile.Compact.FullF.complete,
    ``HP3D.Profile.Compact.FullF.pairs,
    ``HP3D.Profile.Compact.FullFEnd.lower,
    ``HP3D.Profile.Compact.Scan.after_acdef,
    ``HP3D.Profile.Compact.FullE.complete,
    ``HP3D.Profile.Compact.FullE.pairs,
    ``HP3D.Profile.Compact.FullEEnd.lower,
    ``HP3D.Profile.Compact.Scan.after_acde,
    ``HP3D.Profile.Compact.FullD.complete,
    ``HP3D.Profile.Compact.FullD.pairs,
    ``HP3D.Profile.Compact.FullD0End.lower,
    ``HP3D.Profile.Compact.FullD1End.lower,
    ``HP3D.Profile.Compact.Scan.after_acd,
    ``HP3D.Profile.Compact.FullC.complete,
    ``HP3D.Profile.Compact.FullC.pairs,
    ``HP3D.Profile.Compact.FullCEnd.lower,
    ``HP3D.Profile.Compact.Scan.after_ac,
    ``HP3D.Profile.Compact.Scan.complete,
    ``HP3D.Profile.Compact.VertexG.complete,
    ``HP3D.Profile.Compact.VertexG.exact_gap,
    ``HP3D.Profile.Compact.FullGCube.cubic,
    ``HP3D.Profile.Compact.FullA.complete,
    ``HP3D.Profile.Compact.FullA.pairs,
    ``HP3D.Profile.Compact.FullA0End.lower,
    ``HP3D.Profile.Compact.FullA1End.lower,
    ``HP3D.Profile.Compact.VertexF.complete,
    ``HP3D.Profile.Compact.VertexF.exact_gap,
    ``HP3D.Profile.Compact.FullFCube.cubic,
    ``HP3D.Profile.Compact.Rate.linear,
    ``HP3D.Profile.Compact.Rate.restore_individual,
    ``HP3D.Profile.Compact.Rate.numeric,
    ``HP3D.Profile.Compact.Rate.sign,
    ``HP3D.Profile.Compact.VertexE.complete,
    ``HP3D.Profile.Compact.VertexE.exact_gap,
    ``HP3D.Profile.Compact.FullECube.cubic,
    ``HP3D.Profile.Compact.VertexD.complete,
    ``HP3D.Profile.Compact.VertexD.exact_gap,
    ``HP3D.Profile.Compact.VertexG.meets,
    ``HP3D.Profile.Compact.FullCCube.cubic,
    ``HP3D.Profile.Compact.FullD0Cube.cubic,
    ``HP3D.Profile.Compact.FullD1Cube.cubic,
    ``HP3D.Profile.Compact.Rate.join,
    ``HP3D.Profile.Compact.Rate.checked,
    ``HP3D.Profile.Compact.VertexC.complete,
    ``HP3D.Profile.Compact.VertexC.exact_gap,
    ``HP3D.Profile.Compact.VertexE.meets,
    ``HP3D.Profile.Compact.VertexF.meets,
    ``HP3D.Profile.Compact.Pattern.close,
    ``HP3D.Profile.Compact.Pattern.factors,
    ``HP3D.Profile.Compact.Pattern.partition,
    ``HP3D.Profile.Compact.FullA0Cube.cubic,
    ``HP3D.Profile.Compact.FullA1Cube.cubic,
    ``HP3D.Profile.Compact.VertexA.complete,
    ``HP3D.Profile.Compact.VertexA.exact_gap,
    ``HP3D.Profile.Compact.Polar.valid,
    ``HP3D.Profile.Compact.VertexC.meets,
    ``HP3D.Profile.Compact.VertexD.meets,
    ``HP3D.Profile.Compact.Pattern.lower,
    ``HP3D.Profile.Compact.Pattern.first_band,
    ``HP3D.Profile.Compact.VertexA.meets,
    ``HP3D.Profile.Compact.VertexA.linked,
    ``HP3D.Profile.Compact.VertexAMatrix.lower,
    ``HP3D.Profile.Compact.VertexCMatrix.lower,
    ``HP3D.Profile.Compact.VertexDMatrix.lower,
    ``HP3D.Profile.Compact.VertexEMatrix.lower,
    ``HP3D.Profile.Compact.VertexFMatrix.lower,
    ``HP3D.Profile.Compact.VertexGMatrix.lower,
    ``HP3D.Profile.Compact.Scan.after_tables,
    ``HP3D.Profile.Compact.Scan.Band.compare,
    ``HP3D.Profile.Compact.Scan.projected_nonneg,
    ``HP3D.Profile.Compact.VertexACube.cubic,
    ``HP3D.Profile.Compact.VertexCCube.cubic,
    ``HP3D.Profile.Compact.VertexDCube.cubic,
    ``HP3D.Profile.Compact.VertexECube.cubic,
    ``HP3D.Profile.Compact.VertexFCube.cubic,
    ``HP3D.Profile.Compact.VertexGCube.cubic,
    ``HP3D.Profile.Compact.Scan.apply_table,
    ``HP3D.Profile.Compact.Scan.capacity_price,
    ``HP3D.Profile.Compact.Scan.final_comparison,
    ``HP3D.Profile.Compact.Scan.tableA,
    ``HP3D.Profile.Compact.Scan.tableC,
    ``HP3D.Profile.Compact.Scan.tableD,
    ``HP3D.Profile.Compact.Scan.tableE,
    ``HP3D.Profile.Compact.Scan.tableF,
    ``HP3D.Profile.Compact.Scan.tableG,
    ``HP3D.Profile.Compact.VertexAPrice.bound,
    ``HP3D.Profile.Compact.VertexAPrice.checked,
    ``HP3D.Profile.Compact.Scan.paired,
    ``HP3D.Profile.Compact.Scan.vertex_term,
    ``HP3D.Profile.Compact.Scan.reconstruct,
    ``HP3D.Profile.Compact.Scan.simplex,
    ``HP3D.Profile.Compact.Scan.vertex_weights,
    ``HP3D.Profile.Compact.VertexAG.proved,
    ``HP3D.Profile.Compact.VertexAB.proved,
    ``HP3D.Profile.Compact.VertexAF.proved,
    ``HP3D.Profile.Compact.Sides.after_sides,
    ``HP3D.Profile.Compact.SidesA.solved,
    ``HP3D.Profile.Compact.SidesB.solved,
    ``HP3D.Profile.Compact.Scan.decomposition,
    ``HP3D.Profile.Compact.Scan.exists_weights,
    ``HP3D.Profile.Compact.Narrow.after_exception,
    ``HP3D.Profile.Compact.Narrow.covered,
    ``HP3D.Profile.Compact.NarrowA.solved,
    ``HP3D.Profile.Compact.NarrowB.solved,
    ``HP3D.Profile.Compact.Six.certified,
    ``HP3D.Profile.Compact.Six.band,
    ``HP3D.Profile.Compact.Six.selection,
    ``HP3D.Profile.Compact.Six.kept,
    ``HP3D.Profile.Compact.Six.on_H,
    ``HP3D.Profile.Compact.Six.on_K,
    ``HP3D.Profile.Compact.Six.short_lower,
    ``HP3D.Profile.Compact.Six.all_lower,
    ``HP3D.Profile.Compact.Six.even_lower,
    ``HP3D.Profile.Compact.ShortA.proved,
    ``HP3D.Profile.Compact.ShortB.proved,
    ``HP3D.Profile.Compact.PlaneA.proved,
    ``HP3D.Profile.Compact.PlaneB.proved,
    ``HP3D.Profile.Compact.Six.estimatesA,
    ``HP3D.Profile.Compact.Six.estimatesB,
    ``HP3D.Profile.Compact.Six.estimatesC,
    ``HP3D.Profile.Compact.Six.estimatesD,
    ``HP3D.Profile.Compact.Six.estimatesE,
    ``HP3D.Profile.Compact.Six.estimatesF,
    ``HP3D.Profile.Compact.Six.estimatesG,
    ``HP3D.Profile.Compact.Joint.price,
    ``HP3D.Profile.Compact.Joint.product,
    ``HP3D.Profile.Compact.Joint.grouped,
    ``HP3D.Profile.Compact.Narrow.input,
    ``HP3D.Profile.Compact.ExceptA.proved,
    ``HP3D.Profile.Compact.ExceptB.proved,
    ``HP3D.Profile.Compact.Middle.after_middle,
    ``HP3D.Profile.Compact.Middle.covered,
    ``HP3D.Profile.Compact.MiddleA.proved,
    ``HP3D.Profile.Compact.MiddleB.proved,
    ``HP3D.Profile.Compact.MiddleC.proved,
    ``HP3D.Profile.Compact.MiddleD.proved,
    ``HP3D.Profile.Compact.MiddleE.proved,
    ``HP3D.Profile.Compact.MiddleF.proved,
    ``HP3D.Profile.Compact.MiddleG.proved,
    ``HP3D.Profile.Compact.MiddleH.proved,
    ``HP3D.Profile.Compact.MiddleI.proved,
    ``HP3D.Profile.Compact.Clear.after_clearance,
    ``HP3D.Profile.Compact.Clear.substitute,
    ``HP3D.Profile.Compact.Clear.band,
    ``HP3D.Profile.Compact.Clear.price,
    ``HP3D.Profile.Compact.Clear.small_lower,
    ``HP3D.Profile.Compact.Four.after_four,
    ``HP3D.Profile.Compact.Four.cutoff,
    ``HP3D.Profile.Compact.RatesA.certificate,
    ``HP3D.Profile.Compact.RatesB.certificate,
    ``HP3D.Profile.Compact.RatesC.certificate,
    ``HP3D.Profile.Compact.RatesD.certificate,
    ``HP3D.Profile.Compact.FourA.proved,
    ``HP3D.Profile.Compact.FourB.proved,
    ``HP3D.Profile.Compact.FourC.proved,
    ``HP3D.Profile.Compact.FourD.proved,
    ``HP3D.Profile.Compact.Four.band,
    ``HP3D.Profile.Compact.Four.differences,
    ``HP3D.Profile.Compact.Four.selection,
    ``HP3D.Profile.Compact.Four.line,
    ``HP3D.Profile.Compact.Paired.after_paired,
    ``HP3D.Profile.Compact.Paired.cutoff,
    ``HP3D.Profile.Compact.CubicA.certificate,
    ``HP3D.Profile.Compact.CubicB.certificate,
    ``HP3D.Profile.Compact.CubicC.certificate,
    ``HP3D.Wide.Tensor.conclude,
    ``HP3D.Profile.Compact.Vector.quick_sound,
    ``HP3D.Profile.Compact.Vector.transfer,
    ``HP3D.Profile.Compact.Vector.joint,
    ``HP3D.Profile.Compact.Vector.portions,
    ``HP3D.Profile.Compact.PairedA.proved,
    ``HP3D.Profile.Compact.PairedB.proved,
    ``HP3D.Profile.Compact.PairedC.proved,
    ``HP3D.Profile.Compact.Vector.fast_sound,
    ``HP3D.Profile.Compact.Paired.band,
    ``HP3D.Profile.Compact.Paired.lower,
    ``HP3D.Profile.Compact.Paired.selection,
    ``HP3D.Profile.Compact.Slot.after_slot,
    ``HP3D.Profile.Compact.Slot.cutoff,
    ``HP3D.Profile.Compact.Slot.residual,
    ``HP3D.Profile.Compact.IntervalA.certificate,
    ``HP3D.Profile.Compact.IntervalB.certificate,
    ``HP3D.Profile.Compact.IntervalC.certificate,
    ``HP3D.Wide.Tensor.transfer,
    ``HP3D.Profile.Compact.Vector.total,
    ``HP3D.Wide.Tensor.Mixed.verified,
    ``HP3D.Wide.Tensor.square_bound,
    ``HP3D.Profile.Compact.SlotARev.proved,
    ``HP3D.Profile.Compact.SlotBRev.proved,
    ``HP3D.Profile.Compact.SlotCRev.proved,
    ``HP3D.Profile.Compact.Adjusted.after_adjustment,
    ``HP3D.Profile.Compact.Adjusted.high,
    ``HP3D.Profile.Compact.Adjusted.bounds,
    ``HP3D.Profile.Compact.Slot.band,
    ``HP3D.Profile.Compact.Slot.lower,
    ``HP3D.Profile.Compact.Slot.kept,
    ``HP3D.Profile.Compact.Merge.after_merge,
    ``HP3D.Profile.Compact.Merge.cutoff,
    ``HP3D.Profile.Compact.Merge.lower,
    ``HP3D.Profile.Compact.Merge.Eligible.bound,
    ``HP3D.Profile.Compact.Merge.eligible,
    ``HP3D.Wide.Tensor.verified,
    ``HP3D.Wide.Tensor.Good.mul,
    ``HP3D.Profile.Runs.Strip.Detour.Library.after_cutoff,
    ``HP3D.Profile.Compact.finish_residual,
    ``HP3D.Profile.Compact.domain,
    ``HP3D.Profile.Compact.Cubic.cutoff,
    ``HP3D.Profile.Compact.Cubic.cover,
    ``HP3D.Profile.Compact.Cubic.short,
    ``HP3D.Profile.Compact.Reprice.part,
    ``HP3D.Profile.Compact.Ten.cutoff,
    ``HP3D.Profile.Compact.Ten.short,
    ``HP3D.Profile.Compact.Ten.cover,
    ``HP3D.Profile.Compact.Flow.clearance,
    ``HP3D.Profile.Compact.high_match,
    ``HP3D.Profile.Compact.Flow.range,
    ``HP3D.Profile.Compact.Range.long_cap,
    ``HP3D.Profile.Runs.Strip.Detour.Library.late,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Refined.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.after_refined,
    ``HP3D.Profile.Compact.Run.lower,
    ``HP3D.Profile.Compact.Run.recovered,
    ``HP3D.Profile.Compact.Credits.short,
    ``HP3D.Profile.Compact.Credits.positive,
    ``HP3D.Profile.Compact.Credits.lower,
    ``HP3D.Profile.Compact.Credits.savings_nonneg,
    ``HP3D.Profile.Compact.Prices.limits,
    ``HP3D.Profile.Compact.Flow.separated,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Refined.through5392,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Refined.Tree.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Refined.sound,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Refined.test_ok,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Six.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.after_six,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Six.tree,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Six.data_ok,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Six.test_ok,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Six.Tree.both,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Six.Tree.enough,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Six.Tree.funded,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Six.Tariff.covers,
    ``HP3D.Profile.Runs.Strip.Detour.Library.via_prefixes,
    ``HP3D.Profile.Runs.Strip.Detour.Library.sufficient,
    ``HP3D.Profile.Runs.Strip.Detour.Library.assembled,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Affine.represents,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Balanced.plain,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Balanced.steep,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Balanced.pays,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Fund.one,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Fund.join,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.reduced,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.BasicCoverage.coverage,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.Stock.restore,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.shorten,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.Inflate.insert,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.Gate.old,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.restore,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.interface,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.charges,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.all_sizes,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.kernel_row,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.paid,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.allowed,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Dense.across,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Progress.pays,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Relay.single,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Relay.join,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Relay.skip,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Plan.stop,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.Relay.weaken,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.bill_iff,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.cut,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.steep_zero,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Train.one_after,
    ``HP3D.Profile.Runs.Strip.Detour.Library.comparison,
    ``HP3D.Profile.Runs.Strip.Detour.Library.Offered.bound,
    ``HP3D.Profile.Runs.Strip.Detour.Library.match_target,
    ``HP3D.Profile.Runs.Strip.Detour.Library.realize,
    ``HP3D.Profile.Runs.Strip.Detour.Library.passage,
    ``HP3D.Profile.Runs.Strip.Detour.Library.bounds,
    ``HP3D.Profile.Runs.Strip.Detour.follows,
    ``HP3D.Profile.Runs.Strip.Detour.touched_le,
    ``HP3D.Profile.Runs.Strip.Detour.Batch.grants,
    ``HP3D.Profile.Runs.Strip.Detour.Request.select,
    ``HP3D.Profile.Runs.Strip.Detour.verified,
    ``HP3D.Profile.Runs.Strip.Detour.Panel.place,
    ``HP3D.Profile.Runs.Strip.Section.raiseTo,
    ``HP3D.Profile.Runs.Strip.Detour.from_arcs,
    ``HP3D.Profile.Runs.Strip.Detour.arc_sound,
    ``HP3D.Profile.Runs.Strip.Detour.lanes_valid,
    ``HP3D.Profile.Runs.Strip.Detour.check_sound,
    ``HP3D.Profile.Runs.Strip.Move.Valid.bound,
    ``HP3D.Profile.Runs.Strip.Move.Valid.supply,
    ``HP3D.Profile.Runs.Strip.Move.pair,
    ``HP3D.Profile.Runs.Strip.Joint.basic,
    ``HP3D.Profile.Runs.Strip.Joint.takeFirst,
    ``HP3D.Profile.Runs.Strip.Joint.takeLast,
    ``HP3D.Profile.Runs.Strip.Move.later,
    ``HP3D.Profile.Runs.Strip.Move.prior,
    ``HP3D.Profile.Runs.Strip.Bend.ordinary,
    ``HP3D.Profile.Runs.Strip.Bend.first,
    ``HP3D.Profile.Runs.Strip.Bend.lastPay,
    ``HP3D.Profile.Runs.Strip.due_eq,
    ``HP3D.Profile.Runs.Strip.Kind.comparison,
    ``HP3D.Profile.Runs.Strip.Ticket.Supply.value,
    ``HP3D.Profile.Runs.Strip.Kind.money,
    ``HP3D.Profile.Runs.Strip.score,
    ``HP3D.Profile.Runs.Strip.arch,
    ``HP3D.Profile.Runs.Strip.assemble,
    ``HP3D.Profile.Runs.Strip.balance,
    ``HP3D.Profile.Runs.Strip.Extra.combine,
    ``HP3D.Profile.Runs.Strip.spine_add,
    ``HP3D.Profile.Runs.Skew.offer4,
    ``HP3D.Profile.Runs.Skew.earns,
    ``HP3D.Profile.Runs.Skew.remaining,
    ``HP3D.Profile.Runs.Skew.stack,
    ``HP3D.Profile.Runs.Skew.Pinned.initial,
    ``HP3D.Profile.Runs.Skew.parsed,
    ``HP3D.Profile.Runs.Skew.Row.join,
    ``HP3D.Profile.Runs.Skew.piece_fill,
    ``HP3D.Profile.Runs.Skew.joint,
    ``HP3D.Profile.Runs.Skew.deletion,
    ``HP3D.Profile.Runs.Skew.across,
    ``HP3D.Profile.Runs.Skew.within,
    ``HP3D.Profile.Runs.Skew.Rates.frequent,
    ``HP3D.Profile.Runs.Skew.Rates.accurate,
    ``HP3D.Profile.Runs.Skew.rates,
    ``HP3D.Profile.Runs.Skew.invoice,
    ``HP3D.Profile.Runs.Skew.tangent_lower,
    ``HP3D.Profile.Runs.Depth.earns,
    ``HP3D.Profile.Runs.Depth.remaining,
    ``HP3D.Profile.Runs.Depth.make,
    ``HP3D.Profile.Runs.Depth.runCost_le,
    ``HP3D.Profile.Runs.Depth.joint,
    ``HP3D.Profile.Runs.Depth.transverse_paid,
    ``HP3D.Profile.Runs.Depth.central_paid,
    ``HP3D.Profile.Runs.Depth.Rates.scales,
    ``HP3D.Profile.Runs.Depth.rates,
    ``HP3D.Profile.Runs.Depth.Rates.mean,
    ``HP3D.Profile.Runs.Depth.Rates.frequent,
    ``HP3D.Profile.Runs.Depth.window,
    ``HP3D.Profile.Runs.Depth.height_rate,
    ``HP3D.Profile.Runs.Depth.length_rate,
    ``HP3D.Profile.Runs.Depth.row_invoice,
    ``HP3D.Profile.Runs.Depth.suffices_edges,
    ``HP3D.Profile.Runs.Depth.scaled,
    ``HP3D.Profile.Runs.Depth.payment,
    ``HP3D.Profile.Runs.Depth.parse,
    ``HP3D.Profile.Runs.Depth.Row.within,
    ``HP3D.Profile.Runs.Depth.price_eq,
    ``HP3D.Profile.Runs.Depth.Row.assemble,
    ``HP3D.Profile.Runs.Depth.Row.debit,
    ``HP3D.Profile.Runs.Depth.Row.cheap,
    ``HP3D.Profile.Runs.Depth.Valid.filled,
    ``HP3D.Profile.Runs.Depth.spec,
    ``HP3D.Profile.Runs.Depth.income_eq,
    ``HP3D.Profile.Runs.six_earns,
    ``HP3D.Profile.Runs.physical,
    ``HP3D.Profile.Runs.Tiles.Sweep.combined,
    ``HP3D.Profile.Runs.Tiles.Sweep.Setup.error_bound,
    ``HP3D.Profile.Runs.Tiles.Sweep.Setup.realize,
    ``HP3D.Profile.Runs.Tiles.Sweep.Scale.setup,
    ``HP3D.Profile.Runs.Tiles.Sweep.pieces,
    ``HP3D.Profile.Runs.Tiles.Pads.traverse,
    ``HP3D.Profile.Runs.Tiles.Pads.port_cost,
    ``HP3D.Profile.Runs.Tiles.Pads.meet,
    ``HP3D.Profile.Runs.Tiles.Pads.make_half,
    ``HP3D.Profile.Runs.Tiles.Pads.Tip.bridge,
    ``HP3D.Profile.Runs.Tiles.Pads.Tip.leave,
    ``HP3D.Profile.Runs.Tiles.Prism.joint,
    ``HP3D.Profile.Runs.Tiles.Prism.account_for,
    ``HP3D.Profile.Runs.Tiles.Prism.bound,
    ``HP3D.Profile.Runs.Tiles.Prism.Fits.volume,
    ``HP3D.Profile.Runs.Tiles.Prism.Fits.side,
    ``HP3D.Profile.Runs.Tiles.Missing.deletion,
    ``HP3D.Profile.Runs.Tiles.Missing.cost_bound,
    ``HP3D.Profile.Runs.Tiles.Missing.pool_clear,
    ``HP3D.Profile.Runs.Tiles.Missing.roof_sub,
    ``HP3D.Profile.Runs.Tiles.Missing.physical,
    ``HP3D.Profile.Runs.Tiles.MaskRows.funded,
    ``HP3D.Profile.Runs.Tiles.MaskRows.regularity,
    ``HP3D.Profile.Runs.Tiles.MaskRows.stable,
    ``HP3D.Profile.Runs.Tiles.MaskRows.Smooth.hits,
    ``HP3D.Profile.Runs.Tiles.MaskRows.translate,
    ``HP3D.Profile.Runs.Tiles.MaskRows.inside,
    ``HP3D.Profile.Runs.Tiles.Accounts.pay,
    ``HP3D.Profile.Runs.Tiles.Accounts.bill,
    ``HP3D.Profile.Runs.Tiles.Parse.Part.service_bounds,
    ``HP3D.Profile.Runs.Tiles.Parse.Part.stats,
    ``HP3D.Profile.Runs.Tiles.Parse.Exact.covalent,
    ``HP3D.Profile.Runs.Tiles.Parse.Exact.hydro,
    ``HP3D.Profile.Runs.Tiles.Parse.oriented,
    ``HP3D.Profile.Runs.Tiles.Parse.dense,
    ``HP3D.Profile.Runs.Tiles.Parse.Part.flanks,
    ``HP3D.Profile.Runs.Tiles.Parse.panel,
    ``HP3D.Profile.Runs.Tiles.Parse.complete,
    ``HP3D.Profile.Runs.Tiles.Parse.reverse,
    ``HP3D.Profile.Runs.Tiles.FaceRows.choose_shifts,
    ``HP3D.Profile.Runs.Tiles.FaceRows.Rectangle.tests,
    ``HP3D.Profile.Runs.Tiles.FaceRows.paid,
    ``HP3D.Profile.Runs.Tiles.FaceRows.detour,
    ``HP3D.Profile.Runs.Tiles.FaceRows.separate_rows,
    ``HP3D.Profile.Runs.Tiles.FaceRows.enough,
    ``HP3D.Profile.Runs.Tiles.Line.assemble,
    ``HP3D.Profile.Runs.Tiles.Line.cheap,
    ``HP3D.Profile.Runs.Tiles.Line.Match.pair,
    ``HP3D.Profile.Runs.Tiles.Line.Match.triple,
    ``HP3D.Profile.Runs.Tiles.Line.exposed,
    ``HP3D.Profile.Runs.Tiles.Line.donor,
    ``HP3D.Profile.Runs.Tiles.schedule,
    ``HP3D.Profile.Runs.Tiles.refunds,
    ``HP3D.Profile.Runs.Tiles.matched_count,
    ``HP3D.Profile.Runs.Tiles.Planned.mid,
    ``HP3D.Profile.Runs.Tiles.Facing.depths,
    ``HP3D.Profile.Runs.Tiles.bounded,
    ``HP3D.Profile.Runs.Tiles.Chunk.placed,
    ``HP3D.Profile.Runs.Tiles.Chunk.member,
    ``HP3D.Profile.Runs.Tiles.Chunk.donor,
    ``HP3D.Profile.Runs.Tiles.triple,
    ``HP3D.Profile.Runs.Tiles.Chunk.bounds,
    ``HP3D.Profile.Runs.Returns.Layout.locate,
    ``HP3D.Profile.Runs.Returns.Layout.Built.append,
    ``HP3D.Profile.Runs.Returns.Layout.Built.settle,
    ``HP3D.Profile.Runs.Returns.Layout.Built.reverse,
    ``HP3D.Profile.Runs.Returns.Layout.Built.transform,
    ``HP3D.Profile.Runs.Returns.Join.physical,
    ``HP3D.Profile.Runs.Returns.LocalPath.ready,
    ``HP3D.Profile.Runs.Returns.LocalPath.buffered,
    ``HP3D.Profile.Runs.Returns.Long.Style.payment,
    ``HP3D.Profile.Runs.Returns.Long.Mark.sparse,
    ``HP3D.Profile.Runs.Returns.Long.reps,
    ``HP3D.Profile.Runs.Returns.Long.crop,
    ``HP3D.Profile.Runs.Returns.Long.wrap,
    ``HP3D.Profile.Runs.Returns.Long.enter,
    ``HP3D.Profile.Runs.Returns.Long.install,
    ``HP3D.Profile.Runs.Returns.Long.bonus,
    ``HP3D.Profile.Runs.Returns.Long.Roster.peel,
    ``HP3D.Profile.Runs.Returns.Tube.isolated,
    ``HP3D.Profile.Runs.Returns.Tube.turning,
    ``HP3D.Profile.Runs.Returns.Tube.Meet.room,
    ``HP3D.Profile.Runs.Returns.Tube.connector,
    ``HP3D.Profile.Runs.Returns.Tube.arm,
    ``HP3D.Profile.Runs.Returns.Tube.cap,
    ``HP3D.Profile.Runs.Returns.Tube.overlap,
    ``HP3D.Profile.Runs.Returns.Face.through_three,
    ``HP3D.Profile.Runs.Returns.Face.direction,
    ``HP3D.Profile.Runs.Returns.Face.paid_pair,
    ``HP3D.Profile.Runs.Returns.Face.contour,
    ``HP3D.Profile.Runs.Returns.Face.different,
    ``HP3D.Profile.Runs.Returns.Reservation.disjoint,
    ``HP3D.Profile.Runs.Returns.Reservation.Guarded.spill,
    ``HP3D.Profile.Runs.Returns.Join.guarded,
    ``HP3D.Profile.Runs.Returns.Join.amount,
    ``HP3D.Profile.Runs.Columns.boards,
    ``HP3D.Profile.Runs.Columns.bracket,
    ``HP3D.Profile.Runs.Columns.triple_pair,
    ``HP3D.Profile.Runs.Returns.simultaneous,
    ``HP3D.Profile.Runs.Returns.Probe.Source.condition_value,
    ``HP3D.Profile.Runs.abundant,
    ``HP3D.Profile.Runs.earns_iff,
    ``HP3D.Profile.Runs.Supply.dense,
    ``HP3D.Profile.Regular.agrees,
    ``HP3D.Profile.Runs.Returns.robust,
    ``HP3D.Profile.Runs.Returns.guarantee,
    ``HP3D.Profile.Runs.layouts,
    ``HP3D.Profile.Runs.extra,
    ``HP3D.Profile.Runs.Formula.result,
    ``HP3D.Profile.Runs.Depth.certified,
    ``HP3D.Profile.Runs.Depth.attainable,
    ``HP3D.Profile.Runs.Depth.table_spec,
    ``HP3D.Wide.dot_test,
    ``HP3D.Profile.Runs.certify,
    ``HP3D.Profile.Runs.locate,
    ``HP3D.Profile.Runs.returns,
    ``HP3D.Profile.Runs.streak_rate,
    ``HP3D.Profile.Runs.excess_rate,
    ``HP3D.Profile.Compact.without32,
    ``HP3D.Profile.Stats.region,
    ``HP3D.Profile.Compact.conclude,
    ``HP3D.Profile.Compact.realization,
    ``HP3D.Profile.Compact.support,
    ``HP3D.Profile.Compact.present,
    ``HP3D.Profile.Compact.dual,
    ``HP3D.Profile.Local.Batch.Quotient.sheet,
    ``HP3D.Profile.Local.Batch.Quotient.rates,
    ``HP3D.Profile.Local.Batch.Quotient.law,
    ``HP3D.Profile.Local.Batch.Quotient.overlap,
    ``HP3D.Profile.Local.Batch.shifted,
    ``HP3D.Profile.Local.Batch.read,
    ``HP3D.Profile.Local.Batch.checked,
    ``HP3D.Profile.Local.Batch.forward,
    ``HP3D.Profile.Local.Batch.reverse,
    ``HP3D.Profile.Local.Mask.Poly.exact_table,
    ``HP3D.Profile.Local.Mask.Poly.projected,
    ``HP3D.Profile.Local.Mask.Poly.offer,
    ``HP3D.Profile.Local.Mask.Poly.size,
    ``HP3D.Profile.Local.Mask.Poly.complete,
    ``HP3D.Profile.Local.Mask.Lateral.reading,
    ``HP3D.Profile.Local.Mask.m15,
    ``HP3D.Profile.Local.Mask.m16,
    ``HP3D.Profile.Local.Mask.separate,
    ``HP3D.Profile.Local.Mask.bounded,
    ``HP3D.Profile.Local.Mask.Pair.host_eq,
    ``HP3D.Profile.Local.Mask.Relay.far_read,
    ``HP3D.Profile.Local.Mask.Even.dest_eq,
    ``HP3D.Profile.Scene.Side.Table.sheet,
    ``HP3D.Profile.Scene.Side.Table.admissible,
    ``HP3D.Profile.Scene.Side.Table.request,
    ``HP3D.Profile.Scene.Side.Table.rate,
    ``HP3D.Profile.Scene.Side.Table.unique,
    ``HP3D.Profile.Scene.Side.Table.good,
    ``HP3D.Profile.Scene.Side.Table.nodup,
    ``HP3D.Profile.Scene.Side.Table.count,
    ``HP3D.Profile.Scene.Side.improvement,
    ``HP3D.Profile.Scene.Side.consumed_cap,
    ``HP3D.Profile.Scene.Side.split_cap,
    ``HP3D.Profile.Scene.Side.realize_score,
    ``HP3D.Profile.Scene.Side.ready,
    ``HP3D.Profile.Scene.Side.physical,
    ``HP3D.Profile.Scene.Side.only,
    ``HP3D.Profile.Scene.Side.no_reserve,
    ``HP3D.Profile.Scene.Side.realized,
    ``HP3D.Profile.Scene.Side.score,
    ``HP3D.Profile.Limit.side,
    ``HP3D.Profile.Scene.Side.diagonal,
    ``HP3D.Profile.Scene.Side.vertical,
    ``HP3D.Lower.Patch.Flank.finite,
    ``HP3D.Lower.Patch.Flank.earns,
    ``HP3D.Lower.Patch.Flank.Paid.gain_sites,
    ``HP3D.Lower.Patch.Flank.edges,
    ``HP3D.Lower.Patch.Flank.legal,
    ``HP3D.Profile.Scene.Assembly.joint,
    ``HP3D.Profile.Scene.Assembly.joint,
    ``HP3D.Profile.Scene.Assembly.shift,
    ``HP3D.Profile.Scene.Assembly.realize,
    ``HP3D.Lower.Patch.Relay.spare_free,
    ``HP3D.Profile.Scene.Assembly.cascade,
    ``HP3D.Profile.Scene.Assembly.along,
    ``HP3D.Profile.Scene.Assembly.transfer,
    ``HP3D.Profile.Scene.Assembly.pair,
    ``HP3D.Profile.Scene.Assembly.lift_job,
    ``HP3D.Profile.Scene.Assembly.away_job,
    ``HP3D.Profile.Scene.Assembly.low_addr,
    ``HP3D.Profile.Scene.Assembly.bound,
    ``HP3D.Lower.Patch.Relay.valid,
    ``HP3D.Lower.Patch.Relay.starts,
    ``HP3D.Profile.Scene.Assembly.assemble,
    ``HP3D.Profile.Scene.Bypass.promised,
    ``HP3D.Profile.Scene.Bypass.changed_erased,
    ``HP3D.Profile.Scene.Bypass.phase,
    ``HP3D.Profile.Scene.Bypass.decode,
    ``HP3D.Profile.Scene.Transfer.promised,
    ``HP3D.Profile.Scene.Transfer.allowed,
    ``HP3D.Profile.Scene.Transfer.shapes,
    ``HP3D.Profile.Scene.Extension.relay_cost,
    ``HP3D.Profile.Scene.Extension.shift_cost,
    ``HP3D.Profile.Scene.Extension.physical,
    ``HP3D.Profile.Scene.Extension.score,
    ``HP3D.Lower.Patch.Relay.earns,
    ``HP3D.Lower.Patch.Relay.Valid.legal,
    ``HP3D.Lower.Patch.Relay.previous_reports,
    ``HP3D.Lower.Patch.Relay.restored_at,
    ``HP3D.Lower.Patch.Relay.Role.table,
    ``HP3D.Profile.Scene.EvenRun.evens,
    ``HP3D.Profile.Scene.EvenRun.budget,
    ``HP3D.Profile.Scene.EvenRun.sound,
    ``HP3D.Profile.Scene.Isolated.isolated,
    ``HP3D.Profile.Scene.Isolated.sound,
    ``HP3D.Profile.Scene.Isolated.usable,
    ``HP3D.Profile.Scene.Trade.runtrade,
    ``HP3D.Profile.Scene.Trade.enough,
    ``HP3D.Profile.Scene.Trade.pay,
    ``HP3D.Profile.Scene.Exchange.exchange,
    ``HP3D.Profile.Scene.Exchange.ready,
    ``HP3D.Profile.Scene.Exchange.event_rate,
    ``HP3D.Profile.Scene.Terminal.swaps,
    ``HP3D.Lower.Patch.Swap.reward,
    ``HP3D.Profile.Limit.extra,
    ``HP3D.Lower.Patch.Swap.earns,
    ``HP3D.Lower.Patch.Swap.legal,
    ``HP3D.Lower.Patch.Swap.no_top,
    ``HP3D.Profile.Scene.Terminal.final_zero,
    ``HP3D.Profile.Scene.Terminal.tail_fund,
    ``HP3D.Profile.Scene.Terminal.zero_bound,
    ``HP3D.Profile.Scene.Terminal.endcap,
    ``HP3D.Profile.Scene.Terminal.earned,
    ``HP3D.Profile.Scene.Revision.consequence,
    ``HP3D.Lower.Patch.Endcap.legal,
    ``HP3D.Lower.Patch.Endcap.support,
    ``HP3D.Lower.Patch.Endcap.used,
    ``HP3D.Lower.Patch.Endcap.finite,
    ``HP3D.Profile.Scene.Terminal.returned,
    ``HP3D.Profile.Scene.Terminal.unspent,
    ``HP3D.Profile.Scene.Bond.terminal_loss,
    ``HP3D.Profile.Scene.Bond.restore_loss,
    ``HP3D.Profile.Scene.Bond.single_only,
    ``HP3D.Profile.Scene.Bond.upper_one,
    ``HP3D.Profile.Scene.Bond.allowance,
    ``HP3D.Profile.Scene.Bond.endpoints,
    ``HP3D.Profile.Scene.Run.forced_score,
    ``HP3D.Profile.Scene.Run.side_price,
    ``HP3D.Profile.Scene.Run.covered,
    ``HP3D.Profile.Scene.Run.enough,
    ``HP3D.Profile.Scene.Run.safe_budget,
    ``HP3D.Profile.Scene.Run.half_bound,
    ``HP3D.Profile.Scene.Run.full_credit,
    ``HP3D.Profile.Scene.allocation,
    ``HP3D.Profile.Scene.repair_bound,
    ``HP3D.Profile.Scene.price_bound,
    ``HP3D.Profile.Scene.triple_net,
    ``HP3D.Profile.Scene.far_triple,
    ``HP3D.Profile.Scene.edge_price,
    ``HP3D.Profile.Scene.change_net,
    ``HP3D.Profile.Scene.hands,
    ``HP3D.Lower.Patch.Release.two_owners,
    ``HP3D.Profile.Scene.account,
    ``HP3D.Profile.Scene.refund_mean,
    ``HP3D.Profile.Scene.edge_claim,
    ``HP3D.Profile.Scene.vertical_bound,
    ``HP3D.Profile.Scene.diagonal_bound,
    ``HP3D.Profile.Scene.side_bound,
    ``HP3D.Profile.Scene.causes,
    ``HP3D.Profile.Scene.diagonal_survival,
    ``HP3D.Profile.Scene.Move.combine,
    ``HP3D.Profile.Scene.Query.formula,
    ``HP3D.Profile.Scene.Query.estimate,
    ``HP3D.Profile.Limit.patched,
    ``HP3D.Profile.Sample.paid_score,
    ``HP3D.Profile.Scene.Query.distinct,
    ``HP3D.Profile.Scene.Move.prob_shift,
    ``HP3D.Profile.Scene.Move.preserve,
    ``HP3D.Profile.Scene.Move.finite,
    ``HP3D.Profile.Scene.compare,
    ``HP3D.Profile.Scene.tends,
    ``HP3D.Profile.Scene.Move.cancel,
    ``HP3D.Lower.Patch.Release.neighbor_score,
    ``HP3D.Lower.Patch.Fund.share_sum,
    ``HP3D.Lower.Patch.Fund.diagonal,
    ``HP3D.Lower.Patch.Fund.payment,
    ``HP3D.Lower.Patch.Fund.identity,
    ``HP3D.Lower.Patch.Fund.nonneg,
    ``HP3D.Lower.Patch.Release.baseline,
    ``HP3D.Lower.Patch.Release.saved_all,
    ``HP3D.Lower.Patch.Release.ledger,
    ``HP3D.Lower.Patch.local_eq,
    ``HP3D.Lower.Patch.Release.cancelled_iff,
    ``HP3D.Lower.Patch.Release.recurrence,
    ``HP3D.Lower.Patch.Release.earnings_after,
    ``HP3D.Lower.Patch.Release.restored_at,
    ``HP3D.Lower.Patch.Release.jobs_at,
    ``HP3D.Lower.Patch.Board.Vacancies.legal,
    ``HP3D.Lower.Patch.Board.bare,
    ``HP3D.Lower.Patch.Duo.vacancy,
    ``HP3D.Lower.Patch.Release.earnings,
    ``HP3D.Lower.Patch.Release.board,
    ``HP3D.Lower.Patch.Release.visit,
    ``HP3D.Lower.Patch.Line.Switch.released,
    ``HP3D.Lower.Patch.Line.Switch.used_eq,
    ``HP3D.Lower.Patch.lift_earnings,
    ``HP3D.Lower.Patch.valid_sheet,
    ``HP3D.Lower.Patch.authorized,
    ``HP3D.Lower.Patch.Board.legal,
    ``HP3D.Lower.Patch.is_free,
    ``HP3D.Lower.Patch.Line.regroup,
    ``HP3D.Lower.Patch.Legal.earns,
    ``HP3D.Lower.Patch.Legal.build,
    ``HP3D.Lower.Patch.Plan.assemble,
    ``HP3D.Lower.Patch.Duo.physical,
    ``HP3D.Lower.Patch.Solo.physical,
    ``HP3D.Lower.Patch.conflict,
    ``HP3D.Profile.Limit.slide_value,
    ``HP3D.Profile.Limit.slide,
    ``HP3D.Profile.Sample.all_lines,
    ``HP3D.Profile.Sample.extra_averaged,
    ``HP3D.Profile.Sample.f_approx,
    ``HP3D.Profile.Sample.v_approx,
    ``HP3D.Profile.Probe.approx,
    ``HP3D.Profile.Probe.factor,
    ``HP3D.Lower.Slide.extra_score,
    ``HP3D.Lower.Slide.full_gain,
    ``HP3D.Lower.Slide.full_payment,
    ``HP3D.Lower.Slide.lateral_bonds,
    ``HP3D.Lower.Slide.vertical_moved,
    ``HP3D.Lower.Slide.starts,
    ``HP3D.Profile.Limit.slide_pairs,
    ``HP3D.Profile.Limit.paired,
    ``HP3D.Profile.Sample.averaged,
    ``HP3D.Profile.Sample.sum_grid,
    ``HP3D.Lower.Slide.paired_score,
    ``HP3D.Lower.Slide.pair_step,
    ``HP3D.Lower.Slide.single_gain,
    ``HP3D.Lower.Slide.restored,
    ``HP3D.Lower.Slide.no_reverse,
    ``HP3D.Lower.Restored.payment,
    ``HP3D.Lower.loss_identity,
    ``HP3D.Lower.Slide.alternating,
    ``HP3D.Lower.Slide.recurrence,
    ``HP3D.Lower.Slide.present,
    ``HP3D.Lower.Slide.saved_at,
    ``HP3D.Profile.Limit.same_reserved,
    ``HP3D.Profile.Limit.same_miss,
    ``HP3D.Scan.mark_rev,
    ``HP3D.Profile.Limit.transverse,
    ``HP3D.Profile.Limit.reserved_eq,
    ``HP3D.Profile.Sample.rolling,
    ``HP3D.Profile.expect.factor,
    ``HP3D.Profile.Sample.total_le,
    ``HP3D.Lower.Slide.transverse,
    ``HP3D.Lower.Slide.build_rows,
    ``HP3D.Lower.Slide.apart,
    ``HP3D.Lower.Slide.incurs,
    ``HP3D.Lower.Inherit.alloc,
    ``HP3D.Lower.Slide.Build.score,
    ``HP3D.Lower.Slide.Build.volume_le,
    ``HP3D.Lower.Slide.common,
    ``HP3D.Lower.Slide.index,
    ``HP3D.Lower.exchange,
    ``HP3D.Lower.upstream,
    ``HP3D.Lower.transfer,
    ``HP3D.Lower.lift_pair,
    ``HP3D.Lower.bypass,
    ``HP3D.Lower.vacant_single,
    ``HP3D.Lower.exchange_single,
    ``HP3D.Lower.shifted,
    ``HP3D.Lower.cascade_end,
    ``HP3D.Profile.Limit.misses_needed,
    ``HP3D.Profile.Limit.wide,
    ``HP3D.Lower.Series.score,
    ``HP3D.Lower.Row.repaired,
    ``HP3D.Lower.Schedule.assemble,
    ``HP3D.Lower.Row.repair,
    ``HP3D.Lower.Elbow.repair,
    ``HP3D.Profile.Limit.restricted,
    ``HP3D.Profile.Limit.achieved33,
    ``HP3D.Profile.Limit.achieved34,
    ``HP3D.Profile.Limit.D_eq,
    ``HP3D.Profile.History.common,
    ``HP3D.Profile.History.law,
    ``HP3D.Profile.Joint.interval,
    ``HP3D.Profile.Joint.same_missed,
    ``HP3D.Profile.Circulation.dual,
    ``HP3D.Profile.finish,
    ``HP3D.Profile.Limit.upper,
    ``HP3D.Profile.Limit.offer34,
    ``HP3D.Profile.Limit.precision,
    ``HP3D.Profile.Limit.signed,
    ``HP3D.Scan.rates,
    ``HP3D.Scan.same,
    ``HP3D.Scan.path_arc,
    ``HP3D.Scan.path_closed,
    ``HP3D.Scan.count_arcs,
    ``HP3D.Scan.right_misses,
    ``HP3D.Lower.Menu.offer33,
    ``HP3D.Lower.Menu.offer34,
    ``HP3D.Lower.Menu.many_positive,
    ``HP3D.Lower.Menu.bare_loans,
    ``HP3D.Lower.Menu.connect,
    ``HP3D.Lower.Menu.region_volume,
    ``HP3D.Lower.Menu.layer,
    ``HP3D.Lower.Loans.rows,
    ``HP3D.Lower.dense_gain,
    ``HP3D.Lower.all_score,
    ``HP3D.Lower.pile,
    ``HP3D.Lower.six_cross,
    ``HP3D.Lower.Interior.fits,
    ``HP3D.Lower.fits_segment,
    ``HP3D.Lower.deck,
    ``HP3D.Lower.Stack.append,
    ``HP3D.Lower.Stack.earns,
    ``HP3D.Lower.Layout.earns,
    ``HP3D.Lower.turn,
    ``HP3D.Lower.seam_left,
    ``HP3D.Lower.loan,
    ``HP3D.Lower.single,
    ``HP3D.Lower.slot_unique,
    ``HP3D.Lower.Ports.route,
    ``HP3D.Lower.Ports.long,
    ``HP3D.Lower.Placed.append,
    ``HP3D.Lower.Placed.earns,
    ``HP3D.after_upper,
    ``HP3D.halo,
    ``HP3D.checked_stars,
    ``HP3D.Lower.homogeneous_uniform,
    ``HP3D.Lower.homogeneous,
    ``HP3D.Lower.paid_credit,
    ``HP3D.Mask.after_stars,
    ``HP3D.Mask.price_eq,
    ``HP3D.Mask.upper_bound,
    ``HP3D.Mask.from_chapters,
    ``HP3D.Mask.debt_spec,
    ``HP3D.Mask.load_eq,
    ``HP3D.Mask.gain_spec,
    ``HP3D.Mask.rebate_spec,
    ``HP3D.Mask.mark_opp,
    ``HP3D.Mask.count_spec,
    ``HP3D.Upper.after_cells,
    ``HP3D.Upper.symB,
    ``HP3D.Upper.send_anti,
    ``HP3D.Upper.cancellation,
    ``HP3D.Upper.aggregate_of_local,
    ``HP3D.Check.b_nonneg,
    ``HP3D.Check.b_perm,
    ``HP3D.Upper.fourC,
    ``HP3D.Upper.symC,
    ``HP3D.Upper.monoC,
    ``HP3D.Check.c_nonneg,
    ``HP3D.Check.c_perm,
    ``HP3D.Upper.remaining,
    ``HP3D.Upper.ray_bound,
    ``HP3D.Upper.Lines.eleven,
    ``HP3D.Upper.Lines.shared,
    ``HP3D.Upper.halo,
    ``HP3D.Upper.target,
    ``HP3D.bounded_turns,
    ``HP3D.two_estimates,
    ``HP3D.Grid.Bank.network,
    ``HP3D.Grid.Layout.exists_of_card,
    ``HP3D.Grid.Layout.inject,
    ``HP3D.Grid.Layout.retain,
    ``HP3D.Grid.Outlet.network,
    ``HP3D.Grid.Network.extend,
    ``HP3D.Grid.Outlet.shell_wire,
    ``HP3D.Grid.Outlet.shell_disjoint,
    ``HP3D.Grid.Outlet.shell_inside,
    ``HP3D.Grid.ladder,
    ``HP3D.Grid.Reach.wire,
    ``HP3D.Grid.Face.Dominant.unique,
    ``HP3D.geometric_reduction,
    ``HP3D.search_time,
    ``HP3D.Cost.optimizer,
    ``CubicHP.Machine.Stack.Fast.poly,
    ``CubicHP.Machine.Stack.Count.mul,
    ``HP3D.Search.selects,
    ``HP3D.Search.maximizes,
    ``HP3D.reduction,
    ``HP3D.ThreeQuarters,
    ``HP3D.against_optimum,
    ``HP3D.charged,
    ``HP3D.output_score,
    ``HP3D.Shape.parse_word,
    ``HP3D.Segment.score_add] ++ localNames
  -- Follow the proof on its own before allowing the other declarations into the queue.
  let proof := ``HP3D.three_quarters_machine
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  for seeds in [[proof], todo] do
    let mut queue := seeds
    while !queue.isEmpty do
      let n := queue.head!
      queue := queue.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some d := kernel.find? n | throwError m!"Missing kernel dependency {n}"
      if let .axiomInfo _ := d then
        unless allowed n do throwError m!"Unapproved kernel axiom {n}"
        axioms := axioms.insert n
      for c in d.getUsedConstantsAsSet do
        unless seen.contains c do queue := c :: queue
    if seeds.head! == proof then
      let library := `HP3D.Profile.Runs.Strip.Detour.Library
      let flex := Name.str library "Flex"
      let families : List (Name × Nat) := [
        (library ++ `Burst.Witness, 1082), (flex ++ `W1, 60520), (flex ++ `W2, 15335),
        (flex ++ `W5, 10890), (flex ++ `W6, 8496), (flex ++ `W7, 637),
        (flex ++ `W19, 1107), (flex ++ `W20, 15907)]
      let mut links : Nat := 0
      for (family, count) in families do
        let restart := if family == library ++ `Burst.Witness then "returns" else "restarts"
        for label in ["entries", "windows", restart, "full", "paid"] do
          let n := Name.str family label
          unless seen.contains n do throwError m!"Missing {n} in {proof}"
        for i in [1:count+1] do
          let n := Name.str family s!"link{i}"
          unless seen.contains n do throwError m!"Missing {n} in {proof}"
          links := links + 1
      for n in [``HP3D.three_quarters, ``HP3D.Paper.statement_iff,
          ``HP3D.halo, ``HP3D.bounded_turns, ``HP3D.search_time,
          ``HP3D.Profile.Compact.Scan.after_acdefg] do
        unless seen.contains n do throwError m!"Missing {n} in {proof}"
      logInfo m!"Proof {proof} reaches {seen.toList.length} declarations, {links} strip links across {families.length} plans. Axioms {axioms.toList}."
  logInfo m!"Kernel traversal reached {seen.toList.length} declarations. Axioms {axioms.toList}."

#print HP3D.ThreeQuarters
#check HP3D.three_quarters
#check HP3D.three_quarters_against_all
#check HP3D.three_quarters_optimum
#check HP3D.three_quarters_machine
#print axioms HP3D.three_quarters
#print axioms HP3D.three_quarters_against_all
#print axioms HP3D.three_quarters_optimum
#print axioms HP3D.three_quarters_machine
#print HP3D.Paper.Statement
#print HP3D.Paper.Walk
#print HP3D.Paper.contacts
#print HP3D.Paper.squared
#print HP3D.Paper.bits
#print HP3D.encode
#print NPComplete.CookLevin.MachineOutputsInTime
#check HP3D.Paper.statement_iff
#print axioms HP3D.Paper.statement_iff
#check HP3D.charged
#print axioms HP3D.charged
#check HP3D.reduction
#print axioms HP3D.reduction
#print axioms HP3D.Search.selects
#print axioms HP3D.Search.maximizes
#print axioms CubicHP.Machine.Stack.Fast.poly
#check HP3D.Cost.optimizer
#print axioms HP3D.Cost.optimizer
#check HP3D.search_time
#print axioms HP3D.search_time
#check HP3D.geometric_reduction
#print axioms HP3D.geometric_reduction
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_1
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_20
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_2
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_5
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_6
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1.sufficient
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup.verify_eq
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W20.sufficient
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_19
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W2.sufficient
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1.shelf144
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_7
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W5.sufficient
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W6.span33
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W6.span11
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W6.span1
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.after_burst
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Direct.Trial.damaged
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Direct.verify_eq
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span77
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Packet.head
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Fast.verify_eq
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span52
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W19.sufficient
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Run.Pages.verify_eq
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span40
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Pages.verify_eq
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.W7.sufficient
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span29
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.finish
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span18
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.exported
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.sound
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.takesPair
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span7
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Flex.cross
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.span0
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Witness.sufficient
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Run.exported
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Trial.verified
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Data.verified
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.Bid.transfer
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.carry_both
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Lane.maximum_safe
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Sample.verified
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.Data.book
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Burst.sufficient
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Train.short_both
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Train.eight
#print axioms HP3D.Profile.Compact.FullG.complete
#print axioms HP3D.Profile.Compact.Scan.after_acdefg
#print axioms HP3D.Profile.Compact.FullF.complete
#print axioms HP3D.Profile.Compact.Scan.after_acdef
#print axioms HP3D.Profile.Compact.FullE.complete
#print axioms HP3D.Profile.Compact.Scan.after_acde
#print axioms HP3D.Profile.Compact.FullD.complete
#print axioms HP3D.Profile.Compact.Scan.after_acd
#print axioms HP3D.Profile.Compact.FullC.complete
#print axioms HP3D.Profile.Compact.Scan.after_ac
#print axioms HP3D.Profile.Compact.FullA.complete
#print axioms HP3D.Profile.Compact.VertexF.complete
#print axioms HP3D.Profile.Compact.VertexE.complete
#print axioms HP3D.Profile.Compact.VertexD.complete
#print axioms HP3D.Profile.Compact.VertexC.complete
#print axioms HP3D.Profile.Compact.VertexA.complete
#print axioms HP3D.Profile.Compact.VertexA.meets
#print axioms HP3D.Profile.Compact.Scan.after_tables
#print axioms HP3D.Profile.Compact.Scan.apply_table
#print axioms HP3D.Profile.Compact.VertexAPrice.bound
#print axioms HP3D.Profile.Compact.Scan.vertex_term
#print axioms HP3D.Profile.Compact.Sides.after_sides
#print axioms HP3D.Profile.Compact.Narrow.after_exception
#print axioms HP3D.Profile.Compact.Joint.price
#print axioms HP3D.Profile.Compact.Middle.after_middle
#print axioms HP3D.Profile.Compact.Clear.after_clearance
#print axioms HP3D.Profile.Compact.Four.after_four
#print axioms HP3D.Profile.Compact.FourA.proved
#print axioms HP3D.Profile.Compact.Four.band
#print axioms HP3D.Profile.Compact.Paired.after_paired
#print axioms HP3D.Profile.Compact.Vector.transfer
#print axioms HP3D.Profile.Compact.PairedA.proved
#print axioms HP3D.Profile.Compact.Paired.band
#print axioms HP3D.Profile.Compact.Slot.after_slot
#print axioms HP3D.Profile.Compact.IntervalA.certificate
#print axioms HP3D.Wide.Tensor.transfer
#print axioms HP3D.Profile.Compact.SlotARev.proved
#print axioms HP3D.Profile.Compact.Adjusted.after_adjustment
#print axioms HP3D.Profile.Compact.Slot.band
#print axioms HP3D.Profile.Compact.Merge.after_merge
#print axioms HP3D.Profile.Compact.Merge.Eligible.bound
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.after_cutoff
#print axioms HP3D.Profile.Compact.Cubic.cutoff
#print axioms HP3D.Profile.Compact.Ten.cutoff
#print axioms HP3D.Profile.Compact.high_match
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.late
#print axioms HP3D.Profile.Compact.Credits.short
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Refined.through5392
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Six.paid
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Six.Tree.both
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.via_prefixes
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Train.Balanced.plain
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Dense.reduced
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Dense.Inflate.insert
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Dense.interface
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Dense.all_sizes
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Dense.kernel_row
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.Train.Progress.pays
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.comparison
#print axioms HP3D.Profile.Runs.Strip.Detour.Library.realize
#print axioms HP3D.Profile.Runs.Strip.Detour.Batch.grants
#print axioms HP3D.Profile.Runs.Strip.Detour.Panel.place
#print axioms HP3D.Profile.Runs.Strip.Detour.from_arcs
#print axioms HP3D.Profile.Runs.Strip.Detour.lanes_valid
#print axioms HP3D.Profile.Runs.Strip.Move.Valid.bound
#print axioms HP3D.Profile.Runs.Strip.Bend.ordinary
#print axioms HP3D.Profile.Runs.Strip.Kind.comparison
#print axioms HP3D.Profile.Runs.Strip.score
#print axioms HP3D.Profile.Runs.Strip.balance
#print axioms HP3D.Profile.Runs.Skew.offer4
#print axioms HP3D.Profile.Runs.Skew.stack
#print axioms HP3D.Profile.Runs.Skew.parsed
#print axioms HP3D.Profile.Runs.Skew.joint
#print axioms HP3D.Profile.Runs.Skew.across
#print axioms HP3D.Profile.Runs.Skew.invoice
#print axioms HP3D.Profile.Runs.Depth.earns
#print axioms HP3D.Profile.Runs.Depth.make
#print axioms HP3D.Profile.Runs.Depth.joint
#print axioms HP3D.Profile.Runs.Depth.Rates.scales
#print axioms HP3D.Profile.Runs.Depth.window
#print axioms HP3D.Profile.Runs.Depth.row_invoice
#print axioms HP3D.Profile.Runs.Depth.payment
#print axioms HP3D.Profile.Runs.Depth.Row.assemble
#print axioms HP3D.Profile.Runs.Depth.Valid.filled
#print axioms HP3D.Profile.Runs.six_earns
#print axioms HP3D.Profile.Runs.Tiles.Sweep.combined
#print axioms HP3D.Profile.Runs.Tiles.Sweep.Setup.realize
#print axioms HP3D.Profile.Runs.Tiles.Pads.traverse
#print axioms HP3D.Profile.Runs.Tiles.Pads.meet
#print axioms HP3D.Profile.Runs.Tiles.Prism.joint
#print axioms HP3D.Profile.Runs.Tiles.Prism.bound
#print axioms HP3D.Profile.Runs.Tiles.Missing.deletion
#print axioms HP3D.Profile.Runs.Tiles.Missing.physical
#print axioms HP3D.Profile.Runs.Tiles.MaskRows.funded
#print axioms HP3D.Profile.Runs.Tiles.MaskRows.stable
#print axioms HP3D.Profile.Runs.Tiles.Accounts.pay
#print axioms HP3D.Profile.Runs.Tiles.Parse.Part.service_bounds
#print axioms HP3D.Profile.Runs.Tiles.Parse.Part.stats
#print axioms HP3D.Profile.Runs.Tiles.Parse.panel
#print axioms HP3D.Profile.Runs.Tiles.FaceRows.choose_shifts
#print axioms HP3D.Profile.Runs.Tiles.FaceRows.paid
#print axioms HP3D.Profile.Runs.Tiles.Line.assemble
#print axioms HP3D.Profile.Runs.Tiles.schedule
#print axioms HP3D.Profile.Runs.Tiles.Chunk.placed
#print axioms HP3D.Profile.Runs.Returns.Layout.locate
#print axioms HP3D.Profile.Runs.Returns.Join.physical
#print axioms HP3D.Profile.Runs.Returns.Long.Style.payment
#print axioms HP3D.Profile.Runs.Returns.Long.reps
#print axioms HP3D.Profile.Runs.Returns.Tube.isolated
#print axioms HP3D.Profile.Runs.Returns.Tube.turning
#print axioms HP3D.Profile.Runs.Returns.Tube.arm
#print axioms HP3D.Profile.Runs.Returns.Face.through_three
#print axioms HP3D.Profile.Runs.Returns.Face.paid_pair
#print axioms HP3D.Profile.Runs.Returns.Reservation.disjoint
#print axioms HP3D.Profile.Runs.Columns.boards
#print axioms HP3D.Profile.Runs.Returns.simultaneous
#print axioms HP3D.Profile.Runs.abundant
#print axioms HP3D.Profile.Runs.Returns.robust
#print axioms HP3D.Profile.Runs.layouts
#print axioms HP3D.Profile.Runs.Formula.result
#print axioms HP3D.Profile.Runs.certify
#print axioms HP3D.Profile.Compact.without32
#print axioms HP3D.Profile.Compact.conclude
#print axioms HP3D.Profile.Local.Batch.Quotient.sheet
#print axioms HP3D.Profile.Local.Batch.shifted
#print axioms HP3D.Profile.Local.Mask.Poly.exact_table
#print axioms HP3D.Profile.Local.Mask.Poly.offer
#print axioms HP3D.Profile.Local.Mask.Lateral.reading
#print axioms HP3D.Profile.Scene.Side.Table.sheet
#print axioms HP3D.Profile.Scene.Side.Table.unique
#print axioms HP3D.Profile.Scene.Side.improvement
#print axioms HP3D.Profile.Scene.Side.realize_score
#print axioms HP3D.Profile.Scene.Side.only
#print axioms HP3D.Profile.Scene.Side.score
#print axioms HP3D.Lower.Patch.Flank.earns
#print axioms HP3D.Lower.Patch.Flank.legal
#print axioms HP3D.Profile.Scene.Assembly.joint
#print axioms HP3D.Profile.Scene.Assembly.cascade
#print axioms HP3D.Profile.Scene.Assembly.pair
#print axioms HP3D.Profile.Scene.Assembly.bound
#print axioms HP3D.Profile.Scene.Bypass.promised
#print axioms HP3D.Profile.Scene.Bypass.decode
#print axioms HP3D.Profile.Scene.Transfer.promised
#print axioms HP3D.Profile.Scene.Extension.relay_cost
#print axioms HP3D.Profile.Scene.Extension.physical
#print axioms HP3D.Lower.Patch.Relay.Valid.legal
#print axioms HP3D.Profile.Scene.EvenRun.evens
#print axioms HP3D.Profile.Scene.Isolated.isolated
#print axioms HP3D.Profile.Scene.Trade.runtrade
#print axioms HP3D.Profile.Scene.Exchange.exchange
#print axioms HP3D.Profile.Scene.Terminal.swaps
#print axioms HP3D.Lower.Patch.Swap.earns
#print axioms HP3D.Profile.Scene.Terminal.final_zero
#print axioms HP3D.Profile.Scene.Terminal.endcap
#print axioms HP3D.Profile.Scene.Bond.terminal_loss
#print axioms HP3D.Profile.Scene.Run.forced_score
#print axioms HP3D.Profile.Scene.repair_bound
#print axioms HP3D.Profile.Scene.account
#print axioms HP3D.Profile.Scene.Query.formula
#print axioms HP3D.Profile.Scene.Move.prob_shift
#print axioms HP3D.Lower.Patch.Release.neighbor_score
#print axioms HP3D.Lower.Patch.Release.baseline
#print axioms HP3D.Lower.Patch.Release.earnings_after
#print axioms HP3D.Lower.Patch.Release.earnings
#print axioms HP3D.Lower.Patch.lift_earnings
#print axioms HP3D.Lower.Patch.Legal.earns
#print axioms HP3D.Profile.Limit.slide_value
#print axioms HP3D.Lower.Slide.extra_score
#print axioms HP3D.Profile.Limit.slide_pairs
#print axioms HP3D.Lower.Slide.single_gain
#print axioms HP3D.Lower.Slide.alternating
#print axioms HP3D.Profile.Limit.transverse
#print axioms HP3D.Lower.Slide.transverse
#print axioms HP3D.Lower.Slide.Build.score
#print axioms HP3D.Lower.exchange
#print axioms HP3D.Profile.Limit.misses_needed
#print axioms HP3D.Lower.Schedule.assemble
#print axioms HP3D.Profile.Limit.restricted
#print axioms HP3D.Profile.History.common
#print axioms HP3D.Profile.finish
#print axioms HP3D.Scan.rates
#print axioms HP3D.Lower.Menu.offer33
#print axioms HP3D.Lower.Menu.connect
#print axioms HP3D.Lower.dense_gain
#print axioms HP3D.Lower.Interior.fits
#print axioms HP3D.Lower.Layout.earns
#print axioms HP3D.Lower.Ports.route
#print axioms HP3D.after_upper
#check HP3D.after_upper
#print axioms HP3D.halo
#print axioms HP3D.Lower.homogeneous_uniform
#print axioms HP3D.Mask.after_stars
#print axioms HP3D.Mask.debt_spec
#print axioms HP3D.Upper.after_cells
#print axioms HP3D.Check.b_nonneg
#print axioms HP3D.Check.c_nonneg
#print axioms HP3D.Upper.remaining
#print axioms HP3D.Upper.Lines.eleven
#print axioms HP3D.Upper.halo
#print axioms HP3D.bounded_turns
#check HP3D.two_estimates
#print axioms HP3D.two_estimates
#print axioms HP3D.Grid.Bank.network
#print axioms HP3D.Grid.Outlet.network
#print axioms HP3D.Grid.Outlet.shell_wire
#print axioms HP3D.Grid.ladder
