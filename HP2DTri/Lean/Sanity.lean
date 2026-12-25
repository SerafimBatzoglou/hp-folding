import Ratio

open Ratio Letter

private def tile : Word := [H,H,H,H]
private def coords (i : Idx tile) : Site :=
  if i.val = 0 then (0,0) else if i.val = 1 then (1,0)
  else if i.val = 2 then (1,1) else (0,1)

private def f : Fold tile where
  pos := coords
  avoid := by
    change ∀ ⦃i j : Idx tile⦄, coords i = coords j → i = j
    decide +kernel
  step := by decide +kernel

example : f.score = 2 := by decide +kernel
example : output f = [false,true,false, true,false,false, false,true,true] := by decide +kernel
example : (line tile).score = 0 := by decide +kernel
example : (line []).score = 0 := by decide +kernel
example : (line [P,P,H,P]).score = 0 := by decide +kernel
example : spell 1 [0,1,3,0] 2 = [P,H,H,P,H,P,P,P,H,H,P,P] := by decide +kernel
example : budget ([0,1,3,0].map flag) = 13 := by decide +kernel
example : budget ([1,0,0,0,2].map flag) = 18 := by decide +kernel
example : cost (spell 0 [1,0,0,0,2] 0) = 23 := by decide +kernel
example : ∀ g : Fold (spell 2 [1,0,0,0,2] 4), g.score ≤ 11 := by
  intro g
  have h := g.conflict_gaps
  change 2 * (g.score : ℤ) + 1 + 1 ≤ 18 + 7 at h
  omega

example : Guarantee 2 3 := by unfold Guarantee; decide +kernel
example : ¬Guarantee 1 2 := by unfold Guarantee; decide +kernel
example : ¬Guarantee 200 300 := by unfold Guarantee; decide +kernel

private def hard : Flags := [.long,.long,.long,.long,.long,.short,.short]
example : upper hard = 14 := by decide +kernel
example : capTest hard 14 = true := by decide +kernel
example : capTest hard 13 = false := by decide +kernel
private def longRun : Flags := [.zero,.zero] ++ List.replicate 9 .long
example : ceiling longRun = 20 := by decide +kernel
example : upper longRun = 19 := by decide +kernel
example : capTest longRun 18 = false := by decide +kernel
example : checkTable (fun _ => [(0,0)]) 35 = false := by decide +kernel
example : ∀ l r : ℕ, ∀ g : Fold (spell l [0,0,2,3,4,5,6,7,8,9,10] r),
    g.score ≤ 19 := by
  intro l r g
  exact g.upper_bound.trans (by decide +kernel)

example : route (0,0) (1,0) (0,1) 1 = [(0,0),(1,1),(1,0)] := by decide +kernel
example : route (0,0) (0,1) (0,1) 1 = [(0,0),(1,1),(0,1)] := by decide +kernel
example : route (0,1) (0,0) (0,1) 2 = [(0,1),(1,2),(1,1),(0,0)] := by decide +kernel
example : ∀ n : ℕ, Strand (route (0,0) (0,1) (0,1) n) (0,0) (0,1) (n+2) := by
  intro n
  exact (route_spec (by decide) (by decide) n).1

private def start : Window := ⟨0,fun p => decide (p.2 = 0),{0}⟩
private def step : Move := ⟨(1,0),0,0,0⟩
example : start.initialOK = true := by decide +kernel
example : start.finalOK = true := by decide +kernel
example : start.test start .zero step 0 = true := by decide +kernel
example : start.test start .zero step 1 = false := by decide +kernel
example : start.test start .zero { step with q := (-1,0) } 0 = false := by decide +kernel
example : start.test { start with label := fun _ => false } .zero step 0 = false := by
  decide +kernel
example : disjoint [⟨(0,0),(1,0)⟩] [⟨(1000,1000),(0,-1)⟩] = false := by decide +kernel

example : Cost.stop (spell 2 [0,1,5,0] 3) 0 = 3 := by decide +kernel
example : Cost.stop (spell 2 [0,1,5,0] 3) 3 = 12 := by decide +kernel
example : Cost.stop (spell 2 [0,1,5,0] 3) 4 = 13 := by decide +kernel
example : Cost.stop (spell 2 [0,1,5,0] 3) 5 = 16 := by decide +kernel

example : delta (zig (0,0) (1,0) (0,1) 4) =
    [(0,1),(0,1),(1,0),(0,-1),(0,-1)] := by decide +kernel
example : delta (zig (0,0) (1,0) (0,1) 3).reverse =
    [(0,1),(0,1),(-1,-1),(0,-1)] := by decide +kernel

example : Cost.key 4 [.zero,.short,.long] 3 = none := by decide +kernel
example : Cost.key 4 [.zero,.short,.long] 2 = some .long := by decide +kernel
example : Cost.key 4 [.zero,.short,.long] ≠ Cost.key 4 [.zero,.short] := by
  intro h
  have := congrFun h 2
  contradiction

-- The first uniform offer is a zero-credit covalent step.
example : Pack.tables.test (Pack.edgeData 0) = true := by decide +kernel
example : Pack.tables.test (Pack.edgeData 0 + 2^28) = false := by decide +kernel
example : Pack.tables.test (Pack.edgeData 0 + 2^61) = false := by decide +kernel
example : Pack.HMask.Pay.test (Pack.payData 0 + 2^102) = false := by decide +kernel

open Lanes in
example : every 3 (meets 3 (fill 3 98) (fill 3 98)) = true := by decide +kernel
open Lanes in
example : every 3 (meets 3 (fill 3 98) (fill 3 98 + 1024)) = false := by decide +kernel
open Lanes in
example : network 2 [⟨1,1023,1023*1024⟩] = true := by decide +kernel
open Lanes in
example : network 2 [⟨1,1023,1*1024⟩] = false := by decide +kernel
open Lanes in
example : network 2 [⟨1,1023*1024,0⟩] = false := by decide +kernel

example : hexNat% "ff10" = 65296 := by decide +kernel
open Lanes in
example : proper 3 (fill 3 98 - 1) = false := by decide +kernel
open Lanes in
example : proper 3 (fill 3 98 + 1024) = true := by decide +kernel

open Pack in
example : individual 0 = [.zero] := by decide +kernel
open Pack in
example : individual 1 = [.short] := by decide +kernel
open Pack in
example : individual 2 = [.long] := by decide +kernel
open Pack in
example : Trace.path 0 [0,0] = false := by decide +kernel
open Pack in
example : Trace.path 0 [247036] = false := by decide +kernel

-- A one-edge prefix record and independent mutations to its fields.
private def trial (x : ℕ) : ℕ → ℕ := fun i =>
  if i = 0 then 2^21 else Pack.Offer.dst (Pack.edgeData 0) + 4 * 2^21 + x

example : Prefix.test (trial 0) 0 = true := by decide +kernel
example : Prefix.test (trial 0) 1 = true := by decide +kernel
example : Prefix.test (trial (2^13)) 1 = false := by decide +kernel
example : Prefix.test (trial (2^21)) 1 = false := by decide +kernel
example : Prefix.test (trial (2^85)) 1 = false := by decide +kernel
example : Prefix.test (trial (247036 * 2^104)) 1 = false := by decide +kernel

-- The two root prices differ by one. Check direct payment and referrals.
section
open Band

private def sampleLevel (a b : ℕ) : Level :=
  ⟨1,b,fun _ => ⟨a,[],[],[]⟩⟩
private def sampleStage (t : ℕ) : Stage :=
  ⟨sampleLevel 121 0,⟨fun _ => 2^16,fun _ => 256+t⟩,false⟩

example : stagePaid (sampleLevel 121 0) = false := by decide +kernel
example : stagePaid (sampleLevel 122 0) = true := by decide +kernel
example : stagePaid (sampleLevel 121 1023) = true := by decide +kernel
example : stagePaid (sampleLevel 120 1023) = false := by decide +kernel
example : rootTest (sampleStage 7) 0 = true := by decide +kernel
example : rootTest (sampleStage 6) 0 = false := by decide +kernel

-- A direct leaf reference is only valid on the empty suffix with the same word.
private def samplePaths : Paths := ⟨trial 0,2⟩
private def baseStage : Stage := ⟨sampleLevel 0 0,Tasks.empty,true⟩
example : resolve samplePaths baseStage 0 4 7 1 = true := by decide +kernel
example : resolve samplePaths baseStage 0 5 7 1 = false := by decide +kernel
example : resolve samplePaths (sampleStage 7) 0 4 7 1 = false := by decide +kernel
example : resolve samplePaths (sampleStage 7) 0 4 6 4 = true := by decide +kernel
example : resolve samplePaths (sampleStage 7) 0 4 7 4 = false := by decide +kernel
end
