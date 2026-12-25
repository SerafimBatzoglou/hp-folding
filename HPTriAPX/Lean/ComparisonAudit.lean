import HPSolution
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Extra checks on the interpretation and separation of the comparison.
No file being judged imports this test. -/
namespace HPClaim.Tests

-- HHH on three mutually adjacent sites scores one, not three or two.
def triangle : Fin 3 → Point := ![(5,3), (6,3), (6,4)]
example : contacts [1,1,1] triangle = 1 := by decide +kernel
example : contacts [1,0,1] triangle = 1 := by decide +kernel
example : contacts [0,1,1] triangle = 0 := by decide +kernel
example : directions [1,0,1] triangle = [0,0,0,0,1,0] := by decide +kernel
example : edge (0,0) (1,1) ∧ ¬edge (0,0) (1,-1) ∧ ¬edge (0,0) (0,0) := by
  decide +kernel
example : blocks [0,1,0,1,0,0,1,0] = 2 ∧ hydrophobics [0,1,0,1,0,0,1,0] = 3 := by
  decide +kernel

end HPClaim.Tests

open Lean Elab Command
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `HPChallenge then
    throwError "Challenge imported into solution"
  let kernel := env.checked.get
  for root in [``HPClaim.apx, ``HPClaim.gap] do
    let some info := kernel.find? root | throwError "Missing theorem"
    let mut todo := info.type.getUsedConstants.toList
    let mut seen : NameSet := {}
    let mut axs : NameSet := {}
    for typesOnly in [true, false] do
      if !typesOnly then
        seen := {}
        todo := [root]
      while let a :: rest := todo do
        todo := rest
        if seen.contains a then continue
        seen := seen.insert a
        let some c := kernel.find? a | throwError m!"Missing declaration {a}"
        if let .axiomInfo _ := c then
          unless [``propext,``Quot.sound,``Classical.choice].contains a do
            throwError m!"Unexpected axiom {a}"
          axs := axs.insert a
        if typesOnly then
          if let some i := env.getModuleIdxFor? a then
            let modName := env.header.moduleNames[i.toNat]!
            if (`TriAPX).isPrefixOf modName || (`CubicHP).isPrefixOf modName ||
                modName == `HPSolution then
              throwError m!"Statement depends on proof library via {a}"
        for d in c.getUsedConstantsAsSet do
          unless seen.contains d do todo := d :: todo
      for d in [``HPClaim.legal, ``HPClaim.contacts, ``HPClaim.edge,
          ``NPComplete.CookLevin.TM0ComputableInPolyTime,
          ``NPComplete.CookLevin.MachineOutputsInTime] do
        unless seen.contains d do throwError m!"Missing dependency {d}"
      let extra := if root == ``HPClaim.apx then
        if typesOnly then [``HPClaim.Problem.inAPX,``HPClaim.directions,``HPClaim.Problem.reduces]
        else [``TriAPX.Binary.unrestricted,``TriAPX.Program.decoderTime,``HPClaim.Bridge.code]
      else
        if typesOnly then [``HPClaim.inNP,``HPClaim.blocks,``HPClaim.hydrophobics]
        else [``TriAPX.Decision.fixedGap,``HPClaim.Bridge.runs]
      for d in extra do
        unless seen.contains d do throwError m!"Missing dependency {d}"
      logInfo m!"{root}, statement only = {typesOnly}, {seen.toList.length} constants, axioms {axs.toList}."

#print axioms HPClaim.apx
#print axioms HPClaim.gap
