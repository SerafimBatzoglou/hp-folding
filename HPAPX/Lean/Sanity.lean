import CubicHP

/-! Small checks using kernel reduction, with explicit coordinates.
    Each witness instantiates the public Fold type. -/
open CubicHP CubicHP.Letter

private def square : Fold [H,P,P,H] where
  pos := fun i => match i.val with
    | 0 => (0,0,0)
    | 1 => (1,0,0)
    | 2 => (1,1,0)
    | _ => (0,1,0)
  unique := by unfold Function.Injective; decide
  step := by decide

example : square.score = 1 := by decide
example : (line [H,H,H,H]).score = 0 := by decide
example : (line [H,P,P,H]).score = 0 := by decide
example : (line []).score = 0 := by decide
example : Spell.word 1 1 [⟨false,[1]⟩] = [P,H,H,H,P,P,P,H,H,P,P,P,H,H,H,P] := by decide
example : (supply (M := 1) (w := 1) (fun _ _ => false) (fun _ _ => true)).gates.length = 32 :=
  by decide

-- Inspect the public predicate alongside the examples during replay.
#print CubicHP.Fold
#print CubicHP.Fold.score
#print CubicHP.Fold.Alternatives
#print CubicHP.Spell.GateLaw

-- A zero-length interior, and the same program occurring twice.
private def repeatStrand : Strand := ⟨false,passes []⟩
private def firstTurn : Spell.Event 1 0 [repeatStrand,repeatStrand] :=
  ⟨[],repeatStrand,[repeatStrand],[],1,[1],rfl,rfl⟩
private def nextCopy : Spell.Event 1 0 [repeatStrand,repeatStrand] :=
  ⟨[repeatStrand],repeatStrand,[],[],1,[1],rfl,rfl⟩

example : firstTurn.left.val = 3 ∧ firstTurn.right.val = 12 := by decide
example : nextCopy.left.val = 110027 ∧ nextCopy.right.val = 110036 := by decide
example : passes [0,2] = [0,2,1,2,0,1,0,2] := by decide
example : acrossGate (0,0,0) (1,0,0) 2 = (14,0,0) := by decide

#print CubicHP.Fold.Switch
#print CubicHP.Fold.Forced
#print CubicHP.Spell.ExactGates
#check CubicHP.Graph.exact_gates

-- The first, middle and final passes for the empty interior.
example : Spell.span ((passes []).take 0) % 2 = 0 := by decide
example : Spell.span ((passes []).take 1) % 2 = 1 := by decide
example : Spell.span ((passes []).take 2) % 2 = 0 := by decide

#print CubicHP.Spell.Center
#print CubicHP.ReturnAt
#print CubicHP.Visit
#check CubicHP.Graph.persistence
#check CubicHP.Graph.center_iff_return

-- Two identical supply intervals with one level each, separated by a hit.
example : (Spell.levels [1,1,2,1,1] 1).card = 2 := by decide
example : (Spell.levels [1,1,2,1,1] 0).card = 4 := by decide
example : waitLength [0,2,2,0,4,2] = 4 := by decide
example : (Spell.catalog 1 0 1 [repeatStrand,repeatStrand]).card = 2 := by decide
#print CubicHP.Spell.owners
#print CubicHP.Spell.overlap

example : (sides (1,0,0)).card = 4 := by decide
example : (0,1,0) ∈ sides (1,0,0) := by decide
example : (-1,0,0) ∉ sides (1,0,0) := by decide
#print CubicHP.Spell.FiveLane
#print CubicHP.Spell.Exchange
#print CubicHP.Spell.Pivot
#print CubicHP.Spell.Transit

-- Two nonconsecutive clock zeros and the single double zero.
example : (List.range 10).map (tick 1) = [0,0,2,0,2,2,2,2,2,2] := by decide
example : (List.range 10).map (readSlot 1 8 true) = [17,16,15,14,13,12,11,10,9,8] := by decide
example : (ends 3).card = 3 ∧ (ends 5).card = 4 := by decide
example : (pairs 3 7).card = 21 := by decide
example : supplyAux [] [trigger,trigger] = [1,1,2,1,1,2,1,1] := by decide
example : (data .AB (M := 1) (w := 1) (fun _ _ => false) (fun _ _ => true)).gates =
    [0,0,2,0,4,2,2,4,2,2] := by decide
#print CubicHP.Compares
#print CubicHP.PacketMatch
#print CubicHP.Graph.Reference
#print CubicHP.Graph.Survives
#print CubicHP.Graph.UsesStart

-- Quantities used in the packet frame and the one-level case.
example : baseOf 0 (passes []) 0 = 0 ∧ baseOf 0 (passes []) 1 = 11 ∧
    baseOf 0 (passes []) 2 = 22 := by decide
example : baseOf 100 (passes [0,2]) 1 = 106 ∧ baseOf 100 (passes [0,2]) 4 = 149 ∧
    baseOf 100 (passes [0,2]) 7 = 172 := by decide
#print CubicHP.Row.Frame
#print CubicHP.Graph.AtRow
#print CubicHP.Graph.PacketRows
#check CubicHP.Graph.Reference.atRow

-- At a pair of consecutive supply hits the returns are at 1, 4, 7.
-- Each return reads a reversal, each intervening third visit a two.
example : ((supplyAux [] [trigger,trigger])[0]?, (supplyAux [] [trigger,trigger])[2]?,
    (supplyAux [] [trigger,trigger])[3]?, (supplyAux [] [trigger,trigger])[5]?) =
    (some 1,some 2,some 1,some 2) := by decide
#print CubicHP.Row.Step
#print CubicHP.Row.Advance
#print CubicHP.Graph.Corridor

-- Reads begin at a level. Reverse steps start immediately before it.
example : (List.range 4).map (fun t => Spell.gateIndex true (atLevel true 4 t)) =
    [3,2,1,0] := by decide
example : (List.range 4).map (fun t => Spell.gateIndex false (atLevel false 4 t)) =
    [4,5,6,7] := by decide
example : SplitGate trigger 4 2 ∧ SplitGate trigger 2 4 ∧ ¬ SplitGate trigger 4 4 ∧
    ¬ SplitGate trigger 2 2 := by unfold SplitGate; decide
#print CubicHP.Graph.Ride
#print CubicHP.Graph.Follows
#print CubicHP.Graph.Comparison
#check CubicHP.Graph.local_decoder

-- Two successive hits give three one-level intervals.
example : (List.range 3).map (firstVisit [trigger,trigger]) = [0,3,6] := by decide
example : (List.range 3).map (returnVisit [trigger,trigger]) = [1,4,7] := by decide
-- One three-level interval has decreasing return indices.
example : (List.range 3).map (returnVisit (inactive [0,2])) = [5,4,3] := by decide
#print CubicHP.Graph.accepts
#print CubicHP.Graph.extract
#check CubicHP.Graph.extraction

#print CubicHP.Graph.Packing
#print CubicHP.Graph.slice
#print CubicHP.Graph.recover
#print CubicHP.Graph.Separates
#check CubicHP.Graph.recovery

open CubicHP.Code
-- A triple collision incurs two units of image loss and three deletions.
example : (duplicates (Finset.range 4) (fun n => n / 3)).card = 3 := by decide
private def pts (i : ℕ) : Site := (i,0,0)
private def collapse (_ : ℕ × Fin 1) := true
-- Exactly at the boundary, both competitors are deleted. The far one survives.
example : (flagged {0,1,3} pts 1 id collapse).card = 2 := by decide
example : (3,0) ∈ kept {0,1,3} pts 1 id collapse := by decide
-- Equal symbols on repeated stream occurrences are allowed.
example : (flagged {0,1,3} pts 1 (fun _ => 0) collapse).card = 0 := by decide
-- Different ports of the same parent can also collide.
example : (flagged {0} pts 0 id (fun _ : ℕ × Fin 2 => false)).card = 2 := by decide
#print CubicHP.Code.Expands
#print CubicHP.Code.Certified
#check CubicHP.Code.Certified.step

example : (streams 2 5).card = 60 := by decide
example : (streams 0 3).card = 0 := by decide
example : (number (g := 1) (n := 3) (q := 5) ((true,none,0,2),4)).2.2.2.val = 14 := by decide
example : (number (g := 1) (n := 3) (q := 5) ((false,some Side.BC,0,1),0)).2.2.2.val = 5 :=
  by decide
example : first (n := 3) (L := 5) (M := 15) rfl (by decide) 2 = 10 := by decide
#print CubicHP.Graph.degreeBound
#print CubicHP.Code.Chain
#check CubicHP.Code.Chain.recovery

-- Tiny parameters exercise ordering only. These maps carry no expansion claim.
private def sample : Graph 1 where
  ab := fun _ => (1,2)
  bc := fun _ => (2,3)
  ac := fun _ => (1,3)
  ab_inj := fun _ _ _ => Subsingleton.elim _ _
  bc_inj := fun _ _ _ => Subsingleton.elim _ _
  ac_inj := fun _ _ _ => Subsingleton.elim _ _

example : sample.endpoints = [.A 1,.C 3,.A 1,.B 2,.B 2,.C 3] := by decide
example : height 2 1 = 1 ∧ packets 2 1 = 16 := by decide
example : sample.label 2 (.B 2) ⟨0,by decide⟩ = true ∧ sample.label 2 (.B 2) ⟨1,by decide⟩ = true ∧
    sample.label 2 (.B 2) ⟨2,by decide⟩ = false := by decide

private def tiny : Family 2 := fun i p j =>
  if i = 0 then
    if h : j.val < bits 2 (i+1) then p.1 ⟨j.val,h⟩ else false
  else p.2.val.testBit j.val

example : sample.names tiny (.C 3) ⟨15,by decide⟩ 0 = true ∧ sample.names tiny (.C 3) ⟨15,by decide⟩ 1 = false :=
  by decide
-- With two levels the outer port changes between positions 15 and 16.
private def toy := cascade tiny 2 1 (fun _ _ _ => false) (.A 7)
example : toy ⟨15,by decide⟩ 0 = false ∧ toy ⟨16,by decide⟩ 0 = true ∧ toy ⟨31,by decide⟩ 0 = true ∧ toy ⟨32,by decide⟩ 0 = false := by decide
#print CubicHP.Code.ImageBound
#print CubicHP.Graph.codedWord
#check CubicHP.Graph.coded_recovery

-- Binary numerical order of squarefree monomials, including the empty mask.
private def primes3 (i : Fin 3) := [2,3,5][i.val]'i.isLt
example : (List.range 8).map (mask 3 primes3) = [1,2,3,6,5,10,15,30] := by decide
#print CubicHP.Code.polySymbol
#check CubicHP.Code.polynomial_image
#check CubicHP.Code.family_exists
#check CubicHP.Code.local_codes
#check CubicHP.Code.recovery_exists

open CubicHP.Build

-- With the first triple at 0..2 the lateral bonds are at 11 and 7.
private def switched := shuttle 2 (1,0) (0,0) (-1,0)
example : switched.length = 23 ∧ switched.map Prod.fst = gap 4 := by decide
example : ((switched.map Prod.snd).drop 8).take 7 =
    [(11,1,0),(11,0,0),(10,0,0),(9,0,0),(8,0,0),(7,0,0),(7,-1,0)] := by decide
example : (high 2 (-1,0) (0,0)).map Prod.snd =
    [(3,-1,0),(4,-1,0),(5,-1,0),(6,-1,0),(6,0,0),(5,0,0),(4,0,0),(3,0,0)] := by decide
example : (low 16 (0,0) (1,0)).map Prod.snd =
    [(15,0,0),(14,0,0),(13,0,0),(12,0,0),(12,1,0),(13,1,0),(14,1,0),(15,1,0)] := by decide
-- A zero-gate interval is a full triple and two reversals on AC.
example : (((leaves (0,0)).interval (0,0) 0 []).ac.map Prod.fst) = core [1,1] := by decide
example : (((leaves (0,0)).next .AB).next .BC).arms =
    [(0,1),(0,-1),(1,0),(-1,0)] := by decide
#print CubicHP.Build.Trace
#print CubicHP.Build.Installed
#print CubicHP.Build.Single
#check CubicHP.Graph.cross_walk

-- One tile has six exposed rails and two with all four side neighbors.
example : (lanes 1 {(1,1)}).card = 8 := by decide
example : (rim 1 {(1,1)}).card = 6 := by decide
example : (protectedRails 1 {(1,1)}).card = 2 := by decide
example : (planes 0 (core [0,2])).card = 13 ∧ (thick 0 (core [0,2])).card = 3 := by decide
example : Spell.weight (idle 1 1) = 61 := by decide
example : (hs (sample.word (M := 1) (w := 1) (fun _ _ _ => false))).card = 492 := by
  rw [Graph.h_exact _ _ (by decide)]
  decide
#print CubicHP.Loaded
#check CubicHP.Build.contact_budget
#check CubicHP.Graph.loaded_deficit

-- Every tile reserves three distinct even rails beyond the grid.
example : beyond (g := 2) 0 2 = (34,2) ∧ beyond (g := 2) 1 0 = (36,2) := by decide
private def shortTip := linePart ⟨false,[]⟩ (1,1)
private def longTip := linePart ⟨true,[2]⟩ (2,1)
example : shortTip.padded.map Prod.fst = [P,H,H,H,P] := by decide
example : shortTip.start = (-1,1,1) ∧ shortTip.stop = (3,1,1) ∧
    longTip.stop = (19,2,1) := by decide
example : (padding 1 1 shortTip longTip).length = 119998 := by
  rw [padding,List.length_replicate]
  decide
#print CubicHP.Build.Parked
#print CubicHP.Build.Routing
#print CubicHP.Build.CanRoute
#check CubicHP.Graph.placement
#check CubicHP.Graph.forward_of_routing

-- Ranking breaks same-y ties by z. Both color combinations are exercised.
open CubicHP.Build.Exterior
example : rank [(3,5),(4,0),(3,7),(2,5)] (3,5) = 2 := by decide
example : slack 1 1 [shortTip,longTip] shortTip longTip % 2 = 0 ∧
    slack 1 1 [shortTip,longTip] longTip longTip % 2 = 0 := by decide
example : cost 1 1 [shortTip,longTip] shortTip longTip
    (top 1 1 [shortTip,longTip] shortTip longTip) = 119998 := by decide
#check CubicHP.Build.canRoute
#check CubicHP.Graph.forward
#print CubicHP.Approx
#print CubicHP.Graph.lossFactor
#check CubicHP.Code.transfer_exists

-- Real threshold arithmetic and both objective orientations.
open CubicHP.Threshold
private def exampleMax : Instance ℕ := ⟨fun x => decide (0 < x ∧ x < 10), id, true, 4⟩
private def exampleMin : Instance ℕ := {exampleMax with maximize := false}
example : exampleMax.test 3 2 2 9 = true ∧ exampleMax.test 3 2 2 8 = false := by decide
example : exampleMin.test 3 2 1 2 = true ∧ exampleMin.test 3 2 1 3 = false := by decide
example : exampleMax.select [12,8,1,9,0] = 9 ∧ exampleMin.select [12,8,1,9,0] = 1 := by decide
example : exampleMax.select [0,10] = 4 ∧ exampleMin.select [] = 4 := by decide
example : copies 2 6 (fun _ : Fin 3 => 3) 0 = 9 ∧
    copies 2 6 (fun _ : Fin 3 => 3) 2 = 3 := by decide
#print CubicHP.Threshold.Instance.ratio
#print CubicHP.Threshold.Source
#print CubicHP.Threshold.answer
#check CubicHP.Threshold.guarantee

-- Each edge type has 27 private edges per triple, two shared edges
-- per element of each of the three parts.
private def parallel : Patch.System 2 1 := fun _ _ => 0
example : Patch.count 2 1 27 = 60 := by decide
example : Patch.edge parallel 0 (Patch.rim 2) = Patch.edge parallel 1 (Patch.rim 2) :=
  (Patch.rim_iff _).mpr rfl
example : Patch.edge parallel 0 7 ≠ Patch.edge parallel 1 7 := by
  intro e
  exact (by decide : (0 : Fin 2) ≠ 1) ((Patch.edge_key _ e).2 (by decide))
#print CubicHP.Patch.Matching
#print CubicHP.Patch.selected
#print CubicHP.Patch.MatchingSource
#check CubicHP.Patch.source

-- Repetition within a clause and one occurrence of another variable.
private def repeated : Clause.Formula 1 2 where
  var i := if i.2 = 1 then 1 else 0
  sign i := if i.2 = 2 then 1 else 0
example : Clause.size 1 = 6 ∧ Clause.triples 1 = 21 := by decide
example : (Clause.cycle repeated).next (0,0) = (0,2) ∧
    (Clause.cycle repeated).next (0,2) = (0,0) ∧
    (Clause.cycle repeated).next (0,1) = (0,1) := by decide
example : Clause.assignment repeated {Clause.serial (.choice (0,0) 1)} 0 = 1 ∧
    Clause.assignment repeated {Clause.serial (.choice (0,0) 1)} 1 = 0 := by decide
#print CubicHP.Clause.FormulaSource
#print CubicHP.Clause.graphs
#check CubicHP.Clause.guarantee

-- Constant predicates and the tie rule in majority rounding.
private def reject : Constraint.Tests 1 0 0 := ⟨fun _ j => Fin.elim0 j,fun _ _ => false⟩
private def accept : Constraint.Tests 1 0 0 := {reject with accepts := fun _ _ => true}
example : Constraint.factor 0 = 2 ∧ Constraint.factor 3 = 40 := by decide
example : (Constraint.violations reject (fun _ => 0)).card = 1 ∧
    (Constraint.violations accept (fun _ => 0)).card = 0 := by decide
example : Clause.Edges.round repeated (fun _ => 1) 0 = 1 := by decide
example : Clause.Edges.round repeated (fun i => if i.val = 0 then 0 else 1) 0 = 1 := by decide
#print CubicHP.Clause.Edges.Local
#print CubicHP.Constraint.Codec
#print CubicHP.Constraint.Tester
#print CubicHP.Constraint.Tested
#check CubicHP.Constraint.from_tester

-- Arithmetical edge cases of the witness code, including q/8 = 0.
example : Witness.length 1 = 16 ∧ Witness.length 2 = 64 ∧
    Witness.length 3 = 256 := by decide
example : Witness.dot (k := 2) ![0,1] ![1,0] = 0 ∧
    Witness.dot (k := 2) ![1,1] ![1,1] = 0 := by decide
#check CubicHP.Witness.distance_book
#check CubicHP.Witness.unique_product
#check CubicHP.Linear.solves
#check CubicHP.Witness.fieldCodec
#check CubicHP.Witness.from_tests

-- A tractable test scale h(i) = i² for the same forward and inverse code.
-- Check an interior point, an integer boundary and the initial interval.
section
open Ratios
example : ratio 2 (fun i => i*i) ⟨7/3,by decide +kernel⟩ = 7/5 := by decide +kernel
example : reverse 2 (fun i => i*i) ⟨7/5,by decide +kernel⟩ = 7/3 := by decide +kernel
example : ratio 2 (fun i => i*i) ⟨2,by decide +kernel⟩ = 5/4 := by decide +kernel
example : reverse 2 (fun i => i*i) ⟨5/4,by decide +kernel⟩ = 2 := by decide +kernel
example : ratio 2 (fun i => i*i) ⟨5,by decide +kernel⟩ = 3 := by decide +kernel
example : reverse 2 (fun i => i*i) ⟨3,by decide +kernel⟩ = 5 := by decide +kernel
#check CubicHP.Ratios.ratioIso
#check CubicHP.Ratios.guarantee
end

-- Decode unused patterns deterministically, including the empty candidate.
example : Alphabet.symbol (s := 2) ![0,0,0] = 0 := by decide
example : Alphabet.symbol (s := 2) ![0,1,1] = 1 := by decide
example : BinarySource.extract 0 ![1] = [] := by decide
example : BinarySource.extract 3 ![1,0,1,0,0,1,0] = [1,0] := by decide
#print CubicHP.Alphabet.TestsFor
#print CubicHP.Expansion.Family
#print CubicHP.BinarySource.Bounded
#check CubicHP.Alphabet.converted
#check CubicHP.Expansion.local_bounds
#check CubicHP.BinarySource.guarantee

-- Concrete field coordinates, repeated and unused slots, vacuous first level.
example : Mix.degree = 257^8 := rfl
example : Mix.shift (m := 8) (3 : Mix.K) 4 2 = 36 := by decide +kernel
example : Mix.graphs 0 ⟨0,by decide +kernel⟩ 0 = 0 := rfl
example : Mix.reduce (d := 3) (n := 4) (N := 11) (by decide) 9 = 1 := by decide
example : Mix.padded (L := 5) (N := 3) (by decide) (Equiv.swap 0 1) 4 = 4 := by decide
example : Mix.padded (L := 5) (N := 3) (by decide) (Equiv.swap 0 1) 0 = 1 := by decide
#print CubicHP.Mix.family
#check CubicHP.Mix.graphs_bound
#check CubicHP.Mix.family_ok
#check CubicHP.BinarySource.from_assignment_tests

-- Uniform tower widths. Witness data length 2 crosses the first width jump.
example : Tower.length 1 = 16 ∧ Tower.length 2 = 256 ∧ Tower.length 4 = 256 ∧
    Tower.length 5 = 65536 := by decide +kernel
example : Tower.logScale 12 3 = 96 := rfl
#check CubicHP.Tower.Chart.twice_degree
#check CubicHP.Tower.Chart.at_root
#check CubicHP.Tower.family_ok
#check CubicHP.Tower.quartic
#print CubicHP.Tower.predicate
#print CubicHP.Tower.target
#print CubicHP.Tower.solution
#check CubicHP.Tower.guarantee

-- The one-row base case requires no amplification rounds.
section
open Amplify
example : Amplify.Amplifier.rounds (Plan.result (0 : Fin 1)).problem = 0 := by decide +kernel
example : Amplify.compression = 1228800 := by decide
example : Amplify.threshold = 161061273600 := by decide
example : (Circuit.out (0 : Fin 1)).run ![1] = true := by decide
example : (Circuit.out (0 : Fin 1)).run ![0] = false := by decide
#print CubicHP.Amplify.Amplifier
#print CubicHP.Amplify.Represents
#check CubicHP.Amplify.guarantee
end

section
open LongCode Amplify
-- Both a loop and two equal vertex tables are allowed.
private def closedGame : Game (Fin 1) (Fin 1) (Fin 2) :=
  ⟨id,id,fun _ p => if p.1 = p.2 then 1 else 0⟩
example : closedGame.Valid (fun _ => 1) := by unfold Game.Valid; decide +kernel
example : (Game.seeds (Numbering.fin 2)).n = 16384 := by decide +kernel
example : (Game.cells (Numbering.fin 1) (Numbering.fin 1) (Numbering.fin 2)).n = 20 :=
  by decide +kernel
example : Game.judge (fun _ => 0) = false := by decide +kernel
example : Game.judge ![0,0,0,0,0,1,0,0,0,0] = true := by decide +kernel
#print CubicHP.LongCode.check
#print CubicHP.LongCode.Game.address
#check CubicHP.LongCode.Game.complete_compile
#check CubicHP.LongCode.Game.compiled_error
end

section
private def swapPorts : PortWalk.Graph (Fin 2) (Fin 2) :=
  ⟨Equiv.prodComm _ _, fun _ => rfl⟩
example : swapPorts.run 1 [0,0,1,0] = (0,[1,0,0,1]) := by decide +kernel
example : swapPorts.atStep 1 [0,0,1,0] 2 = (0,1) := by decide +kernel
example : swapPorts.after 1 [0,0,1,0] 0 2 = (1,[0,0]) := by decide +kernel
example : swapPorts.arrive 1 [0,0,1,0] 2 = 1 := by decide +kernel
example : (PortWalk.tables (Amplify.Numbering.fin 2) (Amplify.Numbering.fin 2) 1).n = 16 :=
  by decide +kernel
#print CubicHP.PortWalk.System.power
#print CubicHP.Amplify.Normalizer
#check CubicHP.PortWalk.System.complete
#check CubicHP.PortWalk.System.sound
#check CubicHP.Amplify.Normalizer.amplifier
end

-- The specialized theorem takes no amplifier, expansion or tester input.
#print CubicHP.Normalize.normal
#print CubicHP.Normalize.fixed
#print CubicHP.Normalize.amplifier
#print CubicHP.CircuitTransfer.target
#print CubicHP.CircuitTransfer.solution
#print CubicHP.Amplify.Represents
#print CubicHP.BinarySource.Bounded
#print CubicHP.Ratios.close
#print CubicHP.Ratios.meets
#check CubicHP.CircuitTransfer.recovery
#check CubicHP.CircuitTransfer.guarantee

-- Three bits per step. The final two codes are invalid.
section
open Direction
example : (instanceOf []).feasible [] = true := by decide +kernel
example : (instanceOf [H]).feasible [] = true := by decide +kernel
example : (instanceOf [H,P]).feasible [1,1,0] = false := by decide +kernel
example : (instanceOf [P,P]).feasible [1,1,1] = false := by decide +kernel
example : (instanceOf [H,H]).feasible [0,0] = false := by decide +kernel
example : (instanceOf [H,P,H]).feasible [0,0,0,0,0,1] = false := by decide +kernel
example : (instanceOf [H,P,P,H]).value [0,0,0,0,1,0,0,0,1] = 1 := by decide +kernel
example : (hp [1,1]).value [0,0,0] = 0 := by decide +kernel
#print CubicHP.Direction.decode
#print CubicHP.Direction.hp
#print CubicHP.Direction.solution
#check CubicHP.Direction.performance
#check CubicHP.Direction.guarantee
#check CubicHP.TransferSize.polynomial_length
end

-- Inspect quantifiers, machine models and the still-conditional theorem.
#print NPComplete.CookLevin.TM0ComputableInPolyTime
#print CubicHP.Machine.Task
#print CubicHP.Machine.Task.Verifier
#print CubicHP.Machine.Task.Approximation
#print CubicHP.Machine.Maps.Correct
#print CubicHP.Machine.Maps.Effective
#print CubicHP.Machine.APXHard
#print CubicHP.Machine.Check
#print CubicHP.Machine.programs
#check CubicHP.Sim.Enumeration.decision_pair
#check CubicHP.Sim.Enumeration.decision_cost
#check CubicHP.Machine.correct
#check CubicHP.Machine.lengths
#check CubicHP.Machine.threshold_implication

-- Zero thresholds, direction of comparison and exact selector interface.
example : Wires.value [true,false,true] = 5 := by decide
example : Wires.limit true 5 2 3 = 7 := by decide
example : Wires.limit false 5 2 3 = 1 := by decide
example : Wires.interpret true 3 0 true = true := by decide
#print CubicHP.Machine.Hardware
#print CubicHP.Machine.Hardware.family
#print CubicHP.Machine.Hardware.reduction
#check CubicHP.Machine.Hardware.exact
#check CubicHP.Machine.Hardware.gates
#check CubicHP.Machine.Hardware.transfer
#check CubicHP.Machine.Hardware.of_effective

-- Packed outputs carry two terminal markers, even on empty or zero-ended words.
example : Machine.Bridge.stackOut [] = [true,true] := by decide
example : Machine.Bridge.stackOut [true,false,false] = [true,true,false,false,true] := by decide
example : Machine.Stack.Run Machine.Stack.finish (Machine.Stack.plain [false])
    (Machine.Stack.output [false]) 18 := Machine.Stack.finish_run _
#print CubicHP.Machine.Stack.Fast
#print CubicHP.Machine.Stack.Implementation
#check CubicHP.Machine.Stack.fix
#check CubicHP.Machine.Stack.sufficient

open CubicHP.Machine.Stack in
example : Simulate.add none [some false] = [none,some false] := by decide +kernel
open CubicHP.Machine.Stack in
example : Simulate.add none [] = [] := by decide +kernel
open CubicHP.Machine.Stack in
example : Simulate.side [none,some false,some true] =
    NPComplete.CookLevin.pairBits [false,true,true] [false,false,true] := by decide +kernel
#check CubicHP.Machine.Stack.Fast.branch
#check CubicHP.Machine.Stack.Fast.iterate
#check CubicHP.Machine.Stack.Simulate.simulation
#check CubicHP.Machine.Stack.poly_iff
#check CubicHP.Machine.Stack.computes_iff
#check CubicHP.Machine.Stack.seedValue
#check CubicHP.Machine.Stack.safeValue

example : Machine.Stack.inc [true,true,true] = [false,false,false,true] := by decide +kernel
example : (Machine.Stack.Scan.read [true,false,true,true] 4).total = 13 := by decide +kernel
example : ((54:ℚ)/24).num.toNat = 9 ∧ ((54:ℚ)/24).den = 4 := by decide +kernel
#check CubicHP.Machine.Stack.ratio_machine
#check CubicHP.Machine.Stack.reverse_machine
#print CubicHP.Machine.Stack.Programs
#check CubicHP.Machine.Stack.transfer
#check CubicHP.Machine.Stack.of_programs

example : Machine.Stack.partialCmp [true,true] [false,false,true] 5 = true := by decide +kernel
example : Machine.Stack.partialCmp [true,false] [true] 3 = true := by decide +kernel
example : Machine.Stack.entry [[]] 0 = [true] := by decide +kernel
example : Machine.Stack.entry [[]] 1 = [false] := by decide +kernel
example : Machine.Stack.bitAt [false] 0 = [true,false] := by decide +kernel
example : Machine.Stack.bitAt [false] 1 = [false] := by decide +kernel
#print CubicHP.Machine.Stack.Accessors
#check CubicHP.Machine.Stack.select_fast
#check CubicHP.Machine.Stack.of_accessors

-- Subtracting one before division allows a remainder equal to the divisor.
example : Machine.Stack.Scale.quot 4 1 12 = 2 := by decide +kernel
example : Machine.Stack.Scale.rem 4 1 12 = 4 := by decide +kernel
example : Machine.Stack.Scale.rem 4 1 0 = 0 := by decide +kernel
example : Machine.Stack.Scale.rem 4 0 12 = 0 := by decide +kernel
#print CubicHP.Machine.Stack.Scale.Setup
#check CubicHP.Machine.Stack.Scale.seed_limit
#check CubicHP.Machine.Stack.Scale.advance_gate
#check CubicHP.Machine.Stack.Scale.setup

example : Wires.Layout.slot (0 : Fin 3) = 2 ∧ Wires.Layout.slot (2 : Fin 3) = 0 := by decide +kernel
open CubicHP.Wires.Layout in
example : let b : Block := ⟨[⟨1,0,fun i _ => i⟩],2⟩
          port 2 b 0 0 = 1 ∧ port 2 b 0 1 = 0 ∧ port 2 b 0 2 = 2 ∧
          port 2 b 1 0 = 2 ∧ port 2 b 1 1 = 2 ∧ port 2 b 1 2 = 2 := by decide +kernel
#check CubicHP.Wires.Layout.family
#check CubicHP.Wires.Layout.budget
#check CubicHP.Wires.Layout.constraints

example : Machine.Stack.records [] = [] := by decide +kernel
example : Machine.Stack.records [[]] = [false] := by decide +kernel
example : Machine.Stack.records [[],[false],[true]] =
    [false,true,false,false,true,true,false] := by decide +kernel
example : Machine.Stack.tableBits [] = [false] ∧
    Machine.Stack.tableBits [[]] = [true,true,false,false] := by decide +kernel
#check CubicHP.Machine.Stack.Reads.tabulate
#check CubicHP.Machine.Stack.Supplies.access
#check CubicHP.Machine.Stack.Layout.compile_machine
#check CubicHP.Machine.Stack.Layout.projection_machine
#check CubicHP.Machine.Stack.Layout.threshold_compile

example : Wires.Layout.order none = 1 ∧ Wires.Layout.order (some true) = 3 := by decide +kernel
example : Wires.Layout.digits 4 15 3 = 16 ∧ Wires.Layout.digits 4 16 3 = 0 := by decide +kernel
#check CubicHP.Wires.Layout.shape
#check CubicHP.Wires.Layout.family_count
#print CubicHP.Machine.Stack.Pins.GateReader
#check CubicHP.Machine.Stack.Pins.row_count
#check CubicHP.Machine.Stack.Pins.reader_iff
#check CubicHP.Machine.Stack.Pins.all_thresholds

open CubicHP.Machine.Stack.Pins in
example : (inlet 12 2 1 3 4 [false] (some true)).rows.head?.map (fun g => g.left) = some 4 ∧
    (inlet 12 2 2 3 5 [false] (some true)).rows.head?.map (fun g => g.left) = some 3 := by
  decide +kernel
#check CubicHP.Machine.Stack.Pins.initial_layer
#check CubicHP.Machine.Stack.Pins.next_layer
#check CubicHP.Machine.Stack.Pins.simulate

example : Machine.Stack.firstIndex [] = 0 ∧ Machine.Stack.firstIndex [false,false] = 0 ∧
    Machine.Stack.firstIndex [false,true,true] = 1 ∧
    Machine.Stack.firstIndex [false,false,true] = 2 := by decide +kernel
example : Wires.Layout.indexBlock 5 3 4 = 27 := by decide +kernel
#check CubicHP.Machine.Stack.Pins.reader
#check CubicHP.Machine.Stack.Pins.uniform
#check CubicHP.Machine.Stack.Pins.polynomial
#check CubicHP.Machine.Stack.unpad_machine
#check CubicHP.Machine.Stack.Pins.candidate_fast

example : Nat.clog 2 1 = 0 := by decide +kernel
example : Nat.clog 2 32 = 5 := by decide +kernel
example : Nat.clog 2 33 = 6 := by decide +kernel
example : 7 ^ Nat.clog 7 50 = 343 := by decide +kernel
#check CubicHP.Machine.Stack.Rounds.iterate
#check CubicHP.Machine.Stack.Pins.fixed_programs
#check CubicHP.Machine.Stack.Rounds.full_shape
#check CubicHP.Machine.Stack.Rounds.source_shape


#check CubicHP.Machine.Stack.Games.compile_machine
#check CubicHP.Machine.Stack.Games.decode_machine
#check CubicHP.Machine.Stack.Rounds.Local
#check CubicHP.Machine.Stack.Rounds.fixed_step
#check CubicHP.Machine.Stack.Rounds.all_rounds


#check CubicHP.Machine.Stack.Rounds.lookup
#check CubicHP.Machine.Stack.Rounds.generate
#check CubicHP.Machine.Stack.Rounds.recover
#check CubicHP.Machine.Stack.Rounds.amplification
#check CubicHP.Machine.Stack.Pins.source_machines
#check CubicHP.Machine.Stack.Pins.decoded_uniform

private def splitTie : Clause.Formula 1 3 where
  var i := if i.2 = 2 then 1 else 0
  sign _ := 1

example : Clause.Edges.round splitTie (fun i => if i = 1 then 1 else 0) 0 = 1 := by decide +kernel
example : Clause.Edges.round splitTie (fun i => if i = 1 then 1 else 0) 1 = 0 := by decide +kernel
example : Clause.Edges.round splitTie (fun _ => 0) 2 = 1 := by decide +kernel

#check CubicHP.Machine.Stack.Forms.reduction
#check CubicHP.Machine.Stack.Pins.signed
#check CubicHP.Machine.Stack.Pins.fromSplit_fast
#check CubicHP.Machine.Stack.Pins.bounded_source

example : Machine.Stack.Forms.advance (0 : Fin 1) = 0 ∧
    Machine.Stack.Forms.advance (4 : Fin 5) = 0 := by decide +kernel
example : Clause.assignment splitTie {Clause.serial (.choice (0,0) 0),
    Clause.serial (.choice (0,1) 1)} 0 = 1 := by decide +kernel
example : Clause.assignment splitTie Finset.univ 2 = 0 := by decide +kernel

#check CubicHP.Machine.Stack.Triples.reduction
#check CubicHP.Machine.Stack.Pins.matched_at
#check CubicHP.Machine.Stack.Pins.token_map
#check CubicHP.Machine.Stack.Pins.fromMatching_fast
#check CubicHP.Machine.Stack.Pins.matching_source

example : Patch.count 2 3 27 = 72 ∧ Patch.count 2 3 6 = 30 := by decide +kernel
example : (Patch.number (p := 2) (n := 3) (d := 27) (.inr (2,1,0))).val = 68 := by decide +kernel
example : ((Machine.Stack.Graphs.order 5).idx (1,2,3)).val = 38 := by decide +kernel
#check CubicHP.Machine.Stack.Patches.Guarantees
#check CubicHP.Machine.Stack.Patches.reduction
#check CubicHP.Machine.Stack.Pins.parts_eq
#check CubicHP.Machine.Stack.Pins.retrieve_eq
#check CubicHP.Machine.Stack.Pins.graph_source

private def threeSizes (i : Fin 3) := i.val+1
example : Threshold.count 1 threeSizes 0 = 11 ∧ Threshold.count 1 threeSizes 1 = 6 ∧
    Threshold.count 1 threeSizes 2 = 4 ∧ Threshold.total 1 threeSizes = 35 := by decide +kernel
example : Machine.Stack.offset threeSizes 2 = 3 := by decide +kernel
example : Machine.Stack.optionBits (fun _ : ℕ => [true]) none = [false] := rfl
example : Machine.Stack.optionBits (fun _ : ℕ => []) (some 2) = [true] := rfl
#check CubicHP.Machine.Stack.Unions.Family.emit
#check CubicHP.Machine.Stack.Unions.Sizes.project
#check CubicHP.Machine.Stack.Pins.union_source
#check CubicHP.Machine.Stack.Coded.Programs
#check CubicHP.Machine.Stack.Coded.agreement
#check CubicHP.Machine.Stack.Pins.of_graph_programs

private def hpTurn : BinarySource.Candidate := [0,0,0,0,1,0,0,0,1]
example : Machine.Stack.Walks.ok [H,P,P,H] hpTurn := by decide +kernel
example : Machine.Stack.Walks.point [H,P,P,H] hpTurn ⟨3,by decide⟩ = (0,1,0) :=
  by decide +kernel
example : (Direction.instanceOf [H,P,P,H]).value hpTurn = 1 := by decide +kernel
example : ¬ Machine.Stack.Walks.ok [H,H,H] [0,0,0,0,0,1] := by decide +kernel
example : ¬ Machine.Stack.Walks.ok [P,P] [1,1,0] := by decide +kernel
example : ¬ Machine.Stack.Walks.ok [H,H] [0,0] := by decide +kernel
example : Machine.Stack.Walks.ok [] [] := by decide +kernel
#check CubicHP.Machine.Stack.Walks.valid_iff
#check CubicHP.Machine.Stack.Walks.validate
#check CubicHP.Machine.Stack.Walks.score
#check CubicHP.Machine.Stack.Walks.verifier
#check CubicHP.Machine.Stack.Walks.verification
#check CubicHP.Machine.Stack.Coded.Extraction
#check CubicHP.Machine.Stack.Coded.of_checked

example : Machine.Stack.Slices.prefer ({1} : Finset ℕ) {2} = {2} := by decide +kernel
example : Machine.Stack.Slices.prefer ({1,2} : Finset ℕ) {2} = {1,2} := by decide +kernel
example : Machine.Stack.Slices.largest (fun i : Fin 4 => ({i.val} : Finset ℕ))
    (List.finRange 4) = {3} := by decide +kernel
example : ((packetList 2 3).product (packetList 2 3)).find?
    (fun q => decide (q.1.1.val = 1 ∧ q.2.2.val = 2)) = some ((1,0),(0,2)) :=
  by decide +kernel
#check CubicHP.Machine.Stack.Slices.maximum
#check CubicHP.Machine.Stack.Slices.first
#check CubicHP.Machine.Stack.Slices.binding
#check CubicHP.Machine.Stack.Slices.extract
#check CubicHP.Machine.Stack.Slices.recovery
#check CubicHP.Machine.Stack.Coded.LayoutProgram
#check CubicHP.Machine.Stack.Coded.of_layout

example : (Machine.Stack.Weave.scan [⟨0,false⟩,⟨2,false⟩,⟨2,true⟩,⟨2,true⟩]).finish =
    [0,2,1,2,0,1,0,2,2,1,1,2,1,1] := by decide +kernel
example : (Machine.Stack.Weave.scan []).finish = [1,1] := by decide +kernel
example : returnVisit [⟨0,false⟩,⟨2,false⟩,⟨2,true⟩,⟨2,true⟩] 1 = 4 := by decide +kernel
example : Machine.Stack.Weave.pieces 0 0 [] = [] := by decide +kernel
#check CubicHP.Machine.Stack.Weave.supplyRows
#check CubicHP.Machine.Stack.Weave.generate
#check CubicHP.Machine.Stack.Weave.layout
#check CubicHP.Machine.Stack.Coded.TagProgram
#check CubicHP.Machine.Stack.Coded.programs_of_tags
#check CubicHP.Machine.Stack.Coded.of_tags

example : Code.height 1 1 = 3 := by decide +kernel
example : Code.packets 1 1 = 64 := by decide +kernel
example : (Machine.Stack.Coding.digit 2 0 37).val = 5 := by decide +kernel
example : (Machine.Stack.Coding.digit 2 1 37).val = 2 := by decide +kernel
example : Machine.Stack.Coding.vertex (.B 4) ≠ Machine.Stack.Coding.vertex (.C 4) :=
  by decide +kernel
#check CubicHP.Machine.Stack.Coding.dimensions
#check CubicHP.Machine.Stack.Coding.root
#check CubicHP.Machine.Stack.Coding.name_eq
#check CubicHP.Machine.Stack.Coding.SymbolProgram
#check CubicHP.Machine.Stack.Coding.expand
#check CubicHP.Machine.Stack.Coding.tags
#check CubicHP.Machine.Stack.Coding.of_symbols

example : Machine.Stack.BinaryTower.shift 1 [true,true] = [true,false] := by decide +kernel
example : Machine.Stack.BinaryTower.unshift 1 [true,false] = [true,true] := by decide +kernel
example : Machine.Stack.BinaryTower.times 1 [false,true] [false,true] = [true,true] :=
  by decide +kernel
example : Machine.Stack.BinaryTower.times 2 [false,false,true,false] [false,false,true,false] =
    [true,false,false,true] := by decide +kernel
#check CubicHP.Machine.Stack.Quad.compute
#check CubicHP.Machine.Stack.BinaryTower.multiply
#check CubicHP.Machine.Stack.BinaryTower.ground_law
#check CubicHP.Machine.Stack.BinaryTower.extension_law
#check CubicHP.Machine.Stack.BinaryTower.adjusted
#check CubicHP.Machine.Stack.BinaryTower.powerFast

example : Machine.Stack.BinaryTower.form 1 1 [true,false,true,false] [false,false]
    [true,false] = [true,false] := by decide +kernel
example : Machine.Stack.BinaryTower.form 1 1 [true,false,true,false] [true,false]
    [true,false] = [false,false] := by decide +kernel
example (T : Machine.Task) (h : T.Approximation) :
    ∃ F : Machine.Maps T, F.Correct ∧ F.Effective :=
  Machine.unrestricted_cubic_hp_apx_hard T h
#check CubicHP.Machine.Stack.BinaryTower.evalBits
#check CubicHP.Machine.Stack.BinaryTower.formFast
#check CubicHP.Machine.Stack.BinaryTower.symbol_order
#check CubicHP.Machine.Stack.BinaryTower.symbols
#check CubicHP.Machine.unrestricted_cubic_hp_apx_hard
#check CubicHP.Machine.unrestricted_cubic_hp_certificate
#check CubicHP.Machine.unrestricted_walk_transfer
