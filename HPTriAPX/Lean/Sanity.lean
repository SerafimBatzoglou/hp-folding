import TriAPX

/-! Independent concrete checks of contact order, word restrictions and
a sharp six-site example. No native code proof evaluation. -/

open TriAPX TriAPX.Letter

namespace Check

def specimen : Word := [P,H,P,P,H,P,P,H,P,P,H,P,P,H,P,P,H,P]

def sites : List Site := [(-1,-1), (0,0), (-1,0), (0,1), (1,1), (1,2),
  (2,3), (2,2), (3,3), (3,2), (2,1), (3,1), (3,0), (2,0), (2,-1),
  (1,-1), (1,0), (0,-1)]

def atSite : Idx specimen → Site := sites.get

set_option maxHeartbeats 2000000 in
def sample : Fold specimen where
  pos := atSite
  avoid := by
    have h : ∀ i j, atSite i = atSite j → i = j := by decide +kernel
    exact fun _ _ => h _ _
  step := by decide +kernel

theorem isolated : Isolated specimen := by
  constructor <;> decide +kernel

example : (hs specimen).card = 6 ∧ (starts specimen).card = 6 := by decide +kernel
example : sample.score = 9 := by decide +kernel

theorem specimen_optimum : optimum specimen = 9 := by
  have h := optimum_blocks isolated
  have l := sample.le_optimum
  have e : sample.score = 9 := by decide +kernel
  have b : (starts specimen).card = 6 := by decide +kernel
  have a : (hs specimen).card = 6 := by decide +kernel
  omega

example : (line [H,H]).score = 0 := by decide +kernel
example : (line []).score = 0 := by decide +kernel
example : (line specimen).score = 0 := by decide +kernel
example : ¬ Adj (0,0) (1,-1) := by decide +kernel
example : Adj (0,0) (1,1) := by decide +kernel
example : (starts [P,H,P,H,P,P,H,P]).card = 2 := by decide +kernel

#print axioms specimen_optimum
end Check

namespace Check
def strip : Word := [P,H,P,P,H,P,P,H,P,H,P,H,P,P,H,P,P,H,P,P,H,P,H,P,H,P]
def walk : List Site := [(-1,-1),(0,0),(-1,0),(-1,1),(0,1),(0,2),(1,2),(1,1),
  (2,2),(2,1),(3,2),(3,1),(4,2),(5,2),(4,1),(5,1),(5,0),(4,0),(4,-1),(3,-1),
  (3,0),(2,-1),(2,0),(1,-1),(1,0),(0,-1)]

def stripSite : Idx strip → Site := walk.get

set_option maxHeartbeats 2000000 in
def witness : Fold strip where
  pos := stripSite
  avoid := by
    have h : ∀ i j : Idx strip, stripSite i = stripSite j → i = j := by decide +kernel
    exact fun _ _ => h _ _
  step := by decide +kernel

example : witness.score = 17 := by decide +kernel
example : (starts strip).card = 6 := by decide +kernel
example : (markers strip).card = 2 := by decide +kernel
set_option maxHeartbeats 2500000 in
example : witness.scan = {(⟨7,by decide⟩,⟨24,by decide⟩)} := by decide +kernel
end Check

namespace Check

def bent : Word := [H,H,H,H]
def bend : Idx bent → Site := ([(0,0),(1,0),(1,1),(2,1)] : List Site).get
def zig : Fold bent where
  pos := bend
  avoid := by
    have u : ∀ i j, bend i = bend j → i = j := by decide +kernel
    exact fun _ _ => u _ _
  step := by decide +kernel

def e₁ : Edge bent := (⟨0,by decide⟩,⟨2,by decide⟩)
def e₂ : Edge bent := (⟨1,by decide⟩,⟨3,by decide⟩)
example : e₁ ∈ zig.contacts ∧ e₂ ∈ zig.contacts := by decide +kernel
example : zig.page e₁ = false ∧ zig.page e₂ = true := by decide +kernel

-- A short tail can enter the interior. The assignment can then
-- agree on interleaving contacts. The first cycle is the unit hexagon.
def short : Word := [H,H,H,H,H,H,H]
def curl : Idx short → Site :=
  ([(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1),(0,0)] : List Site).get
def hexagon : Fold short where
  pos := curl
  avoid := by
    have u : ∀ i j, curl i = curl j → i = j := by decide +kernel
    exact fun _ _ => u _ _
  step := by decide +kernel

def e₃ : Edge short := (⟨0,by decide⟩,⟨5,by decide⟩)
def e₄ : Edge short := (⟨2,by decide⟩,⟨6,by decide⟩)
example : e₃ ∈ hexagon.contacts ∧ e₄ ∈ hexagon.contacts := by decide +kernel
example : Alternates Fin.val e₃ e₄ := by unfold Alternates; decide +kernel
example : hexagon.page e₃ = hexagon.page e₄ := by decide +kernel

end Check

namespace Check
open Finset
-- The first possible repetition at the given strict threshold.
def repeatAt (j i : ℕ) := if i = j then 0 else i

example : Sync (repeatAt 16) 17 := by
  intro a b c hab hbc hc M m range'
  have single (e) (he : e ∈ M) : e = (0,16) := by
    have v := m.equal e he
    have := range' e he
    simp only [repeatAt] at v
    simp only [Prod.ext_iff]
    split_ifs at v <;> omega
  by_cases ne : M.Nonempty
  · obtain ⟨e,he⟩ := ne
    have pos := range' _ he
    rw [single _ he] at pos
    simp only at pos
    have sz : M.card ≤ 1 := card_le_one.mpr
      fun x hx y hy => (single x hx).trans (single y hy).symm
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  omega

example : ¬ Sync (repeatAt 15) 16 := by
  intro h
  have align : Alignment (repeatAt 15) 16 {(0,15)} := by constructor <;> decide +kernel
  have t := h 0 1 16 (by decide) (by decide) le_rfl _ align (by decide +kernel)
  rw [card_singleton] at t
  omega
end Check

namespace Check
open Finset TriAPX.Code

example : ({(0,2),(1,3)} : Pairs) ∈ diagrams (range 4) := by decide +kernel
example : ({(0,3),(1,2)} : Pairs) ∉ diagrams (range 4) := by decide +kernel
example : (enumerate 2 4).length = 16 := by decide +kernel

def firstTwo : Tile 2 := fun i => ⟨i.val,lt_of_lt_of_le i.isLt (by decide +kernel)⟩
def oneLetter (n : ℕ) : Tile n := fun _ => ⟨0,by decide +kernel⟩
example : Pass firstTwo := by decide +kernel
example : ¬ Pass (oneLetter 2) := by decide +kernel
example : ¬ Apart firstTwo (oneLetter 2) := by decide +kernel
example : Apart (oneLetter 2) (fun _ => ⟨1,by decide +kernel⟩) := by decide +kernel
end Check

namespace Check

example : (ball (3,-7) 0).card = 1 := by decide +kernel
example : (ball (-1,2) 2).card = 19 := by decide +kernel
example : (wedge 5).card = 15 := by decide +kernel
example : ceilRoot 16 = 4 ∧ ceilRoot 17 = 5 := by decide +kernel
example : gauge (3,-4) = 7 ∧ gauge (-3,-4) = 4 := by decide +kernel
example : (Hex.mk 0 5 0 4 (-3) 3).sites.card = 26 := by decide +kernel

end Check

namespace Check
open Finset

def hexPos (i : ℕ) : Site := vec ⟨i%6,Nat.mod_lt _ (by decide)⟩

def aroundOrigin : Circuit where
  p := hexPos
  len := 6
  pos := by decide
  loop := by decide +kernel
  step := by
    have t : ∀ i ∈ range 6, Adj (hexPos i) (hexPos (i+1)) := by decide +kernel
    exact fun i hi => t i (mem_range.mpr hi)
  simple := by
    have t : ∀ i ∈ range 6, ∀ j ∈ range 6, hexPos i = hexPos j → i = j := by decide +kernel
    exact fun i hi j hj => t i (mem_range.mpr hi) j (mem_range.mpr hj)

theorem enclosed_ball {X : Finset Site} {z o : Site} {r : ℤ} (h : Enclosed X z)
    (s : X ⊆ ball o r) : z ∈ ball o r := by
  unfold ball at s ⊢
  exact h.in_hex s

theorem disk_unit : aroundOrigin.disk = ball 0 1 := by
  have rim : aroundOrigin.rim = dirs := by decide +kernel
  have full : ball 0 1 = insert (0 : Site) dirs := by decide +kernel
  have shell : aroundOrigin.rim ⊆ ball 0 1 := by rw [rim,full]; exact subset_insert ..
  have closed : Sealed aroundOrigin.rim (ball 0 1) := by
    intro z hz out t a
    rw [full,mem_insert,←rim] at hz
    obtain rfl := hz.resolve_right out
    rw [Adj,sub_zero] at a
    rw [full]
    exact mem_insert_of_mem a
  ext z
  rw [aroundOrigin.mem_disk]
  exact ⟨fun h => enclosed_ball h shell,
    fun v => ⟨ball 0 1,v,closed⟩⟩

#print axioms disk_unit
end Check

namespace Check
-- Three ideal centers at alternate corners attain the directional limit.
def centers (i : Fin 3) : Site := rayPoint ⟨2*i.val,by omega⟩ 101
example : ∀ i j : Fin 3, i ≠ j → gauge (centers i - centers j) = 202 := by decide +kernel
example : ∀ i : Fin 3, gauge (centers i) = 101 := by decide +kernel
example : ∀ i : Ray, gauge (rayPoint i 101 - rayPoint (i+1) 101) = 101 := by decide +kernel
end Check

namespace Check
-- Odd length with fractional αR. Both bands are reflected exactly.
example : radiusPart 207 1 100 = 2 ∧ columns 207 2 false = Finset.Icc 2 99 ∧
    columns 207 2 true = Finset.Icc 108 205 := by decide +kernel
example : central 1 100 300 147 ∧ central 1 100 300 153 ∧
    ¬central 1 100 300 146 ∧ ¬central 1 100 300 154 := by
  unfold central
  decide +kernel
-- Adjacent arcs meet at a vertex. An overlap of one step is rejected.
example : Disjoint (stepsOf (1,3)) (stepsOf (3,6)) ∧
    ¬Disjoint (stepsOf (1,3)) (stepsOf (2,6)) := by decide +kernel
example : aroundOrigin.atTime (-1) = vec 5 ∧ aroundOrigin.atTime 6 = vec 0 := by decide +kernel
end Check

namespace Check
open Finset
-- Remove the middle visit to the center. The two ways to read
-- the second interval must give the same six-site boundary.
def viaCenter (flip : Bool) : Idx short → Site :=
  if flip then ([(1,0),(1,1),(0,1),(0,0),(0,-1),(-1,-1),(-1,0)] : List Site).get
  else ([(1,0),(1,1),(0,1),(0,0),(-1,0),(-1,-1),(0,-1)] : List Site).get

def centerFold (flip : Bool) : Fold short where
  pos := viaCenter flip
  avoid := by
    have h : ∀ b, ∀ i j, viaCenter b i = viaCenter b j → i = j := by decide +kernel
    exact fun _ _ => h flip _ _
  step := by cases flip <;> decide +kernel

def smallPair (flip : Bool) : ContactPair (centerFold flip) where
  a := (⟨0,by decide⟩,if flip then ⟨4,by decide⟩ else ⟨6,by decide⟩)
  b := (⟨2,by decide⟩,if flip then ⟨6,by decide⟩ else ⟨4,by decide⟩)
  ha := by cases flip <;> decide +kernel
  hb := by cases flip <;> decide +kernel
  start := by cases flip <;> decide
  overlap := by cases flip <;> decide
  distinct := by cases flip <;> decide

theorem enclosed_center (b : Bool) : (0 : Site) ∈ (smallPair b).circuit.openSites := by
  have pg : (centerFold b).page (smallPair b).a ≠ (centerFold b).page (smallPair b).b := by
    cases b <;> decide +kernel
  apply (smallPair b).open_part pg
  cases b <;> decide +kernel

example : ∀ b : Bool, (smallPair b).circuit.rim = dirs ∧ (smallPair b).circuit.len = 6 :=
  by decide +kernel

#print axioms enclosed_center
end Check

namespace Check
-- An odd radius rounds the two endpoints inward.
example : RoofTime 1001 500 ∧ RoofTime 1001 501 ∧ ¬RoofTime 1001 499 ∧
    ¬RoofTime 1001 502 := by unfold RoofTime; decide +kernel
-- The reversed piece goes from index 6 to 4, then jumps to 0.
def patch : Idx short := ⟨5,by decide⟩
example : (smallPair true).returnTime patch = 4 ∧ (smallPair true).onReturn patch ∧
    ¬(smallPair false).onReturn patch := by unfold ContactPair.onReturn; decide +kernel
example : (smallPair true).across patch ⟨0,by decide⟩ = 2 ∧
    (smallPair true).circuit.atTime (4+2) = (centerFold true).pos ⟨0,by decide⟩ := by
  decide +kernel
end Check

namespace Check
-- Thresholds at ten, correct step in the presence of displacement error.
example : readStep 1 (16,-4) = (1,0) ∧ readStep 1 (18,19) = (1,1) ∧
    readStep 1 (-4,-22) = (0,-1) ∧ readStep 1 (-10,10) = (0,0) := by decide +kernel
-- Three different coordinate systems including a reflection.
example : axesMap 2 1 (17,-31) = (17,-31) ∧ axesMap 0 1 (-31,17) = (17,-31) ∧
    axesMap 5 4 (-17,31) = (17,-31) := by decide +kernel
example : ∀ j k : Ray, NextRay j k →
    axesMap j k (liftAxes j k (13,-7)) = (13,-7) := by decide +kernel
end Check

namespace Check
-- Competing first indices and a tie in the first index.
def extraBent : Edge bent := (⟨0,by decide⟩,⟨3,by decide⟩)
example : pickEdge {e₂,extraBent,e₁} (by decide +kernel) = e₁ := by decide +kernel
example : pickEdge {e₂,extraBent} (by decide +kernel) = extraBent := by decide +kernel
end Check

namespace Check
-- Down by two, then two diagonal rises. The descent bound is sharp.
example : gauge ((3,-2)-(0,0)) + gauge ((5,0)-(3,-2)) = 5+2 ∧
    gauge ((3,-3)-(0,0)) + gauge ((5,0)-(3,-3)) > 5+2 := by decide +kernel
-- Exact normalization retains a strict margin at both ends.
example : inBand 100000 20000 (-200001) ∧ inBand 100000 20000 1 ∧
    ¬inBand 100000 20000 (-200002) ∧ ¬inBand 100000 20000 2 := by
  unfold inBand
  decide +kernel
end Check

namespace Check
-- More edges than the bound on starts. The inner links share
-- either end, and the final link starts where the outer one ends.
def fan : Pairs := {(0,6),(0,3),(3,6),(6,9)}
example : Arches fan 3 := by
  constructor
  · decide +kernel
  · intro a h
    simp only [fan,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    all_goals exact ⟨1,rfl⟩
  decide +kernel
example : fan.card = 4 ∧ (fan.image Prod.fst).card * 3 = 9 ∧
    (fan.image Prod.snd).card * 3 = 9 := by decide +kernel
-- A nested link can have a different residue.
example : Arches {(0,6),(1,4)} 3 := by
  constructor
  · decide +kernel
  · intro a h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨2,rfl⟩
    exact ⟨1,rfl⟩
  decide +kernel
end Check

namespace Check
example : ∀ b : Bool, (smallPair b).circuit.readCenter 1 = (0,0) := by decide +kernel
-- Equality at the midpoint rounds to false.
example : readBit (18,-10) 10 13 = false ∧ readBit (19,-10) 10 13 = true ∧
    readBit (18,-10) 9 13 = true := by decide +kernel
example : Passage 50000 1000 7 (7,-99997) ∧ ¬Passage 50000 1000 7 (7,-99996) ∧
    ¬Passage 50000 1000 7 (100008,-100000) := by unfold Passage; decide +kernel
end Check

namespace Check
example : advanceTime 1 0 = 104000 ∧ advanceTime 1 11 = 150000 ∧
    advanceTime 1 22 = 196000 ∧ advanceLo 1 23 = 192000 := by decide +kernel
example : literalTime 1 0 true = -25000 ∧ literalTime 1 400000 false = 425000 := by
  decide +kernel
def shared : VarData 3 := fun i => if i = 0 then some ((16,2),10) else none
def disjunction : Formula 3 2 := fun i => ⟨⟨0,i == 0⟩,⟨1,true⟩,⟨2,true⟩⟩
example : failures disjunction (rounding 10 shared) = {1} := by decide +kernel
end Check

namespace Check
-- The contact 2 to 4 bypasses the center at index 3.
def skipCenter : Skips (centerFold false) (smallPair false).a.1 (smallPair false).a.2 where
  edges := {(smallPair false).b}
  contact := by decide +kernel
  within := by decide +kernel
  separate := by decide +kernel

example : skipCenter.keep.card = 6 ∧
    skipCenter.elapsed (smallPair false).a.1 (smallPair false).a.2 = 5 ∧
    skipCenter.elapsed (smallPair false).a.2 (smallPair false).b.1 = 3 ∧
    skipCenter.elapsed (smallPair false).a.1 (smallPair false).b.2 = 3 ∧
    skipCenter.saving (smallPair false).a.1 (smallPair false).a.2 = 1 := by
  decide +kernel
end Check

namespace Check
-- Moving from phase 0 to phase 4 changes the cell by 400.
example : cellTime 100000000 100 13 2000 1000000 (-700) 0 975 =
    cellTime 100000000 100 13 2000 1000000 (-700) 4 575 := by decide +kernel
example : rowLength 100000000 100 13 2000 1478 (-700) 1500000000 4 2 =
    rowLength 100000000 100 13 2000 1478 (-700) 1500000000 4 4 := by decide +kernel
example : clearAt 1 true (-1000) 1000 ∧ ¬clearAt 1 true (-999) 1000 ∧
    clearAt 1 false 25000 25000 := by unfold clearAt bottomStart; decide +kernel
end Check

namespace Check
-- Index 0 occurs twice, 1 and 4 occur once, 5 is unused.
def two : Formula 6 2 := fun i =>
  if i.val = 0 then ⟨⟨0,true⟩,⟨1,false⟩,⟨2,true⟩⟩
  else ⟨⟨0,false⟩,⟨3,true⟩,⟨4,false⟩⟩

example : two.live.card = 5 ∧ (two.occurrences 0).card = 2 ∧ (two.occurrences 5).card = 0 := by
  decide +kernel
example : Fintype.card two.DiskId = 481 := by
  rw [two.disk_count,two.column_count]
  decide +kernel
example : (Formula.rowsAt 2 7).onTurn 7 = {0} ∧
    (Formula.rowsAt 2 7).onTurn 54 = {0,1} ∧
    (Formula.rowsAt 2 7).onTurn 101 = {1} ∧
    (Formula.rowsAt 2 7).onTurn 102 = ∅ := by decide +kernel
end Check

namespace Check
-- The minimum allowed gap between two label-one triples.
def duo : Triples (Fin 2) where
  s := 23
  pos i := 13*i.val
  tag _ := 1
  positive := by decide +kernel
  stop := by decide +kernel
  apart := by decide +kernel

example : (List.range 24).map (fun i => duo.spelling.letter (duo.spelling.pad+i)) =
    [H,P,P,H,P,H,P,H,P,P,H,P,P,H,P,P,H,P,H,P,H,P,P,H] := by decide +kernel

example : duo.word.length = 4444 := by rw [duo.spelling.length]; decide +kernel

example : ceiling duo.word = 17 := by
  rw [ceiling,duo.h_count,duo.starts_count]
  decide +kernel

example : (block duo.word (duo.mark 1)).card = 3 := duo.mark_size 1
example : tripleCount 1 147 48 = 7126 := by decide +kernel
end Check

namespace Check
example : Fintype.card (Strip.Arc 1) = 34 := by
  rw [Fintype.card_prod,Strip.links,Fintype.card_bool]
example : highScore sample 7 := by
  have s : sample.score = 9 := by decide +kernel
  have u : ceiling specimen = 9 := by decide +kernel
  rw [highScore,s,u]
  decide +kernel
-- At the minimum sufficient period, equality is possible in the loss estimate.
example : 1*1936 = (82*1*1936+968*164)/164 ∧
    164*1936 = (82*1*1936+968*164)*1 := by decide +kernel
end Check

namespace Check
example : (Strip.solution 1 (by decide)).score = 17 :=
  (Strip.exact_score 1 (by decide)).1
example : optimum (Strip.pair 88 (by decide)).word = 713 :=
  (Strip.exact_score 88 (by decide)).2

-- The independent literal lists check all 26 socket and visit sites
-- of the shortest strip, in backbone order.
example : (List.range 26).map (fun i => Strip.whole 1 i) =
    [(-1,0),(0,0),(-1,-1),(0,-1),(1,0),(1,-1),(2,0),(2,-1),(3,0),(3,-1),(4,-1),(4,0),(5,0),
      (5,1),(4,1),(5,2),(4,2),(3,1),(3,2),(2,1),(2,2),(1,1),(1,2),(0,2),(0,1),(-1,1)] := by
  decide +kernel
end Check

namespace Check
open Slots
-- Socket pairs in actual backbone order for the eight local visits.
example : (List.range 8).map (fun i => (arm 1 i false,arm 1 i true)) =
    [(0,7),(8,9),(10,11),(6,1),(2,5),(12,13),(4,3),(14,15)] := by decide +kernel

-- In a repeated bank the two long pairs are G and L respectively.
example : (start 8 48,finish 8 48,start 8 56,finish 8 56) = (111,32,3,112) := by
  decide +kernel
-- The two wide transitions nest strictly already for k = 1.
example : (lo 1 3,hi 1 3,lo 1 5,hi 1 5) = (6,11,5,12) := by decide +kernel

theorem innerCut : Short 1 3 := ⟨by decide,by decide,by decide,by decide⟩
example : (innerCut.draw (by decide : (0 : ℤ) < 10)).atTime 0 = (80,0) ∧
    (innerCut.draw (by decide : (0 : ℤ) < 10)).atTime 5 = (80,-5) ∧
    (innerCut.draw (by decide : (0 : ℤ) < 10)).atTime 55 = (30,-5) ∧
    (innerCut.draw (by decide : (0 : ℤ) < 10)).atTime 60 = (30,0) := by decide +kernel
end Check

namespace Check
-- The two left-to-right orders for a label-one strip.
example : (List.range 4).map (Exit.outX 4 false) = [-2,6,7,8] ∧
    (List.range 4).map (Exit.outX 4 true) = [6,7,8,9] := by decide +kernel

example : (Exit.path (j := 1) (by decide) true false).start = (6,-2) ∧
    (Exit.path (j := 1) (by decide) true false).finish = (9,-2) ∧
    (Exit.path (j := 1) (by decide) true true).start = (8,-2) ∧
    (Exit.path (j := 1) (by decide) true true).finish = (7,-2) := by decide +kernel
end Check

namespace Check
open Slots
def localRack : Rack 1 100 where
  pos := by decide
  mount _ h := ⟨1,h,by decide,by decide⟩

-- Slots 0 and 7 bound the first visit, and the return goes from 6 to 1.
example : (localRack.visit 0 (by decide)).start = (-3000,0) ∧
    (localRack.visit 0 (by decide)).finish = (4000,0) ∧
    (localRack.visit 3 (by decide)).start = (3000,0) ∧
    (localRack.visit 3 (by decide)).finish = (-2000,0) := by decide +kernel
-- The first exit is at local x=6, the socket at 5 and the first H at 4.
example : localRack.firstH 0 (by decide) = 8002 ∧
    (localRack.visit 0 (by decide)).atTime 8001 = (-3001,8000) ∧
    (localRack.visit 0 (by decide)).atTime (localRack.firstH 0 (by decide)) =
    (-3002,8000) := by decide +kernel
end Check

namespace Check
def flushShell : Hex.Shell := ⟨6,3,2,0,by decide,by decide,by decide,by decide⟩
def movedShell : Hex.Shell := ⟨6,3,2,4,by decide,by decide,by decide,by decide⟩

example : flushShell.boundary.len = 40 ∧ movedShell.boundary.len = 40 ∧
    movedShell.boundary.atTime 3 = (0,-3) ∧ movedShell.boundary.atTime 7 = (-4,-3) ∧
    movedShell.boundary.atTime 16 = (-10,-12) ∧ movedShell.boundary.atTime 37 = (2,-3) ∧
    movedShell.boundary.atTime 40 = (2,0) := by decide +kernel
end Check

namespace Check
def minimalSweep : Sweep := ⟨2,1,2,by decide,by decide,by decide⟩
def cutSweep : Sweep := ⟨3,1,3,by decide,by decide,by decide⟩

set_option maxHeartbeats 1500000 in
example : minimalSweep.path.len = 15 ∧
    (List.range 16).map (fun i => minimalSweep.path.atTime i) =
      [(2,2),(2,1),(1,1),(0,1),(-1,0),(0,0),(1,0),(2,0),
       (1,-1),(0,-1),(-1,-1),(-2,-1),(-2,0),(-1,1),(0,2),(1,2)] := by
  decide +kernel

example : cutSweep.path.len = 31 ∧ ¬cutSweep.path.visits (2,3) ∧
    cutSweep.path.visits (-3,-2) ∧ ¬cutSweep.path.visits (-3,-3) := by
  rw [cutSweep.length,cutSweep.fill,cutSweep.fill,cutSweep.fill]
  decide +kernel
end Check

namespace Check
def smallShell : Hex.Shell := ⟨5,3,3,1,by decide,by decide,by decide,by decide⟩
def smallInset : Hex.Inset smallShell := ⟨1,2,by decide,by decide,by decide⟩

set_option maxHeartbeats 1600000 in
example : smallInset.path.len = 63 ∧
    [0,3,4,59,60,63].map smallInset.path.atTime =
      [(2,0),(2,-3),(2,-4),(1,-4),(1,-3),(1,0)] := by decide +kernel

open Slots
def sampleOuter : Outer 1 100 :=
  ⟨localRack,by decide,⟨12000,90000000,11000,0,by decide,by decide,by decide,by decide⟩,
    by decide,by decide⟩
def shiftedOuter : Outer 1 100 :=
  ⟨localRack,by decide,⟨12000,90000000,11000,1000,by decide,by decide,by decide,by decide⟩,
    by decide,by decide⟩

example : sampleOuter.socket 0 (by decide) = 8001 := by decide +kernel
example : sampleOuter.socket 7 (by decide) = shiftedOuter.socket 7 (by decide) :=
  sampleOuter.socket_shift shiftedOuter rfl rfl _
example : sampleOuter.core.len = shiftedOuter.core.len :=
  sampleOuter.core_length shiftedOuter rfl rfl
end Check

namespace Check
def entryLead : Slots.Lead := ⟨-5,-1,2,3,0,by decide,by decide,by decide,by decide⟩
def exitLead : Slots.Lead := ⟨2,5,2,0,4,by decide,by decide,by decide,by decide⟩

example : entryLead.path.len = 11 ∧ [0,3,5,9,11].map entryLead.path.atTime =
    [(-5,3),(-5,0),(-5,-2),(-1,-2),(-1,0)] ∧
    exitLead.path.len = 11 ∧ [0,2,5,7,11].map exitLead.path.atTime =
    [(2,0),(2,-2),(5,-2),(5,0),(5,4)] := by decide +kernel

example : sampleOuter.framePath.start = (-22500000,-90000000) ∧
    sampleOuter.framePath.finish = (22500000,-67500000) := by
  rw [sampleOuter.frame_ends.1,sampleOuter.frame_ends.2]
  decide +kernel

example : shiftedOuter.slide.start = (-22500000,0) ∧
    shiftedOuter.slide.finish = (22500000,0) := by
  rw [shiftedOuter.slide_ends.1,shiftedOuter.slide_ends.2]
  decide +kernel

example : sampleOuter.slide.len = shiftedOuter.slide.len :=
  sampleOuter.slide_length shiftedOuter rfl rfl
end Check

namespace Check
open Slots
-- C A D C B D B A for one strip per bank.
example : (List.finRange (8*1)).map (fun i => ((owner i).1.val,(owner i).2)) =
    [(0,false),(2,false),(3,false),(0,true),(1,false),(3,true),(1,true),(2,true)] := by
  decide +kernel

example : sampleOuter.slideText.word = shiftedOuter.slideText.word :=
  sampleOuter.slide_word shiftedOuter rfl rfl

example : (sampleOuter.folded shiftedOuter).score = 68 ∧ optimum sampleOuter.slideText.word = 68 := by
  have e := sampleOuter.slide_value shiftedOuter rfl rfl
  have t : ∑ a, (8*sampleOuter.rack.markSize a+9) = 68 := by
    change (∑ _ : Fin (4*1), (17 : ℕ)) = 68
    simp
  rwa [t] at e
end Check

namespace Check
open Slots

def fourRack : Rack 1 100 where
  pos := by decide
  mount r h := ⟨(r : ℤ)+1,h,by omega,by omega⟩

-- K = 90,000,000. Use the limiting tolerance and radius.
def fullUnit : Outer 1 100 :=
  ⟨fourRack,by decide,
    ⟨10^18*720000000,90000000,11000,0,by decide,by decide,by decide,by decide⟩,
    by decide,by decide⟩

example : fullUnit.slideText.mirror.word = fullUnit.slideText.word.reverse :=
  fullUnit.slideText.mirror_word

example : (fullUnit.item fullUnit.slideText.reverseInsert).Sized 720000000 (10^18*720000000) :=
  fullUnit.sized _ (by decide) le_rfl

theorem distinct_tags : Function.Injective fullUnit.rack.markSize := by
  intro a b
  change ((a.val : ℤ)+1).toNat = ((b.val : ℤ)+1).toNat → a = b
  intro e
  exact Fin.ext (by omega)

example (f : Fold fullUnit.slideText.word) (best : f.score = optimum fullUnit.slideText.word) :
    fullUnit.standalone.good f := fullUnit.perfect_links distinct_tags best

example : optimum fullUnit.slideText.word = 116 := by
  have t : ∑ a, (8*fullUnit.rack.markSize a+9) = 116 := by
    decide +kernel
  exact (fullUnit.slide_value fullUnit rfl rfl).2.trans t
end Check

namespace Check

def schedule : DiskLabels := ⟨6,2,3,by decide,.plain⟩
local instance : NeZero schedule.levels := ⟨by decide⟩

-- Two levels, three residues, four strips. Test first, last, wrap and level boundary.
example : schedule.base = 100 ∧ schedule.bound = 124 ∧ schedule.spacing = 34800 ∧
    schedule.label 0 0 0 = 101 ∧ schedule.label 0 3 0 = 101 ∧
    schedule.label 0 2 3 = 112 ∧ schedule.label 1 0 0 = 113 ∧
    schedule.label 1 2 3 = 124 ∧ schedule.label 1 5 3 = 124 := by decide +kernel

example : Function.Injective (schedule.rack 1 5).markSize :=
  schedule.distinct 1 5

example (R : ℤ) (big : 10^18*schedule.error ≤ R) (a : ℤ)
    (left : 0 ≤ a) (right : a+schedule.width ≤ R) :
    (schedule.refUnit 1 5 big).slideText = (schedule.unit 1 5 R a left right).slideText :=
  schedule.same 1 5 big left right
end Check

namespace Check

def surround : Triples (Unit × Bool) where
  s := 94
  pos a := if a.2 then 80 else 0
  tag _ := 2
  positive _ := by decide
  stop a := by split <;> decide
  apart := by decide +kernel

def interiorPair : Triples (Unit × Bool) where
  s := 28
  pos a := if a.2 then 15 else 2
  tag _ := 1
  positive _ := by decide
  stop a := by split <;> decide
  apart := by decide +kernel

-- Two inserted intervals meet at one polar site. The second reads backwards.
def twoInserts : Triples.Inlay Unit Bool Unit where
  outer := surround
  part _ := interiorPair
  start b := if b then 44 else 16
  rev := id
  buffer _ := by unfold Triples.Buffered; decide +kernel
  fits := by decide +kernel
  clear := by decide +kernel
  order := by decide +kernel

example : twoInserts.host.pos (.inl (),false) = 0 ∧
    twoInserts.host.pos (.inr (false,()),false) = 18 ∧
    twoInserts.host.pos (.inr (false,()),true) = 31 ∧
    twoInserts.host.pos (.inr (true,()),true) = 47 ∧
    twoInserts.host.pos (.inr (true,()),false) = 60 ∧
    twoInserts.host.pos (.inl (),true) = 80 := by decide +kernel

example : ceiling twoInserts.host.word = 59 := by
  rw [twoInserts.host.full_value (twoInserts.paired (fun _ => rfl) (fun _ _ => rfl))]
  decide +kernel

end Check

namespace Check
open Finset Triples.Inlay

-- Dropping the second insertion drops exactly its four strip identifiers.
example : (kept (α := Unit) (γ := Fin 4) ({true} : Finset Bool))ᶜ.card = 4 := by
  rw [omitted]
  simp

example : (.inl () : Key Unit Bool (Fin 4)) ∈ kept {true} ∧
    (.inr (false,2) : Key Unit Bool (Fin 4)) ∈ kept {true} ∧
    (.inr (true,2) : Key Unit Bool (Fin 4)) ∉ kept {true} := by decide +kernel

example : fullUnit.slideText.mirror.Traces fullUnit.slide.reverse univ :=
  fullUnit.slide_traces.reverse
end Check

namespace Check
def noExtra : Thin.Fit 2 4 3 12 :=
  Thin.exactLength (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def parityTurn : Thin.Fit 2 4 3 23 :=
  Thin.exactLength (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def allExtra : Thin.Fit 2 4 3 24 :=
  Thin.exactLength (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example : noExtra.path.len = 12 ∧ noExtra.path.atTime 9 = (2,3) ∧
    allExtra.path.len = 24 ∧ allExtra.path.atTime 19 = (5,2) := by decide +kernel

set_option maxHeartbeats 1300000 in
example : [0,1,2,3,9,12,13,16,17,19,20,22,23].map parityTurn.path.atTime =
    [(-2,0),(-2,1),(-3,1),(-2,2),(2,4),(5,4),(5,3),(2,3),(2,2),(4,2),(4,1),(2,1),(2,0)] ∧
    parityTurn.down.atTime 11 = (-5,-4) ∧ parityTurn.down.finish = (2,0) := by
  decide +kernel

example : Thin.width 7 4 = 51 ∧ Thin.width 7 6 = 35 := by decide +kernel
end Check

namespace Check
def littleHub : Hub := ⟨4,1,by decide,by decide⟩

-- Read the initial ray from outside to inside and check the two turns.
example : Turn.rot (-3,-4) = (4,1) ∧ Turn.rot (-4,-5) = (5,1) ∧
    (List.range 3).map (fun i => littleHub.lead.atTime i) = [(4,1),(4,2),(4,3)] ∧
    (List.range 7).map (fun i => littleHub.north.atTime i) =
      [(3,4),(2,4),(1,4),(0,4),(-1,3),(-2,2),(-3,1)] ∧
    (List.range 7).map (fun i => littleHub.south.atTime i) =
      [(-4,-1),(-4,-2),(-4,-3),(-4,-4),(-3,-4),(-2,-4),(-1,-4)] := by decide +kernel

def realWing := sampleOuter.wing rfl
example : realWing.first.start = (90000000,67500000) ∧
    realWing.first.finish = (67500000,90000000) ∧
    realWing.second.start = (-67500000,22500000) ∧
    realWing.second.finish = (-90000000,-22500000) := by
  rw [realWing.first_ends.1,realWing.first_ends.2,realWing.second_ends.1,realWing.second_ends.2]
  decide +kernel

example : (realWing.approach realWing).start = (90000000,1) ∧
    (realWing.approach realWing).finish = (-22500000,-90000000) :=
  realWing.endpoints realWing
end Check

namespace Check
open Slots
-- k=9 crosses the period boundary. At k=1 the C tail disappears.
example : (List.range 12).map (Family.tag 0 3) =
    [17,9,10,11,18,19,1,2,3,25,26,27] ∧
    (List.range 4).map (Family.tag 32 1) = [49,41,33,57] ∧
    (List.range 9).map (fun i => Family.tag 32 9 (27+i)) =
    [57,58,59,60,61,62,63,64,57] := by decide +kernel

example : (Family.time 2 (⟨0,by decide⟩ : Fin 9) true).val = 35 ∧
    (Family.time 2 (⟨8,by decide⟩ : Fin 9) true).val = 27 ∧
    (Family.time 1 (⟨0,by decide⟩ : Fin 9) true).val = 62 ∧
    (Family.time 0 (⟨8,by decide⟩ : Fin 9) true).val = 63 := by decide +kernel
end Check

namespace Check
open Slots

def ordinaryEight : GuardScale 8 :=
  ⟨1,10^30*tolerance 8 1,by decide,by decide,le_refl _⟩

example : ordinaryEight.K = 231400000000 ∧
    ordinaryEight.E = 65000000*231400000001 ∧
    ordinaryEight.charge = 2230696000002 := by decide +kernel

example (back : Bool) :
    (ordinaryEight.alone back).frame.Sized ordinaryEight.E ordinaryEight.R :=
  (ordinaryEight.alone back).sized

end Check

namespace Check
open Slots

example : ordinaryEight.initial = 173549999999 ∧ ordinaryEight.step = 347100000000 :=
  by decide +kernel

example : (List.range 4).map (fun i => (Two.cap littleHub).path.atTime i) =
    [(-1,-4),(-1,-5),(0,-5),(1,-5)] := by decide +kernel

example : ∃ f : Fold ((Two.plain ordinaryEight.core).addFrames ordinaryEight).host.word,
    f.score = optimum ((Two.plain ordinaryEight.core).addFrames ordinaryEight).host.word ∧
    ∃ P Q : ContactPair f, Disjoint P.circuit.disk Q.circuit.disk :=
  Two.both ordinaryEight

end Check

namespace Check
def tinyPocket : Pocket :=
  ⟨4,2,3,2,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

-- Two one-site rows on the right, then a climb from (1,2).
set_option maxHeartbeats 1000000 in
example : [0,1,2,5,7,8,9,10,11,13,14,15,23,24,44,45,48].map tinyPocket.path.atTime =
    [(4,4),(4,3),(4,2),(1,2),(1,4),(0,4),(-1,3),(0,3),(0,2),(-2,2),
      (-3,1),(-4,0),(4,0),(3,-1),(-4,-3),(-4,-4),(-1,-4)] := by decide +kernel

def withInsert := tinyPocket.straight (x := 2) (by decide) (by decide)

example : tinyPocket.path.len = 48 ∧ withInsert.reading.len = 50 ∧
    [0,48,49,50].map withInsert.reading.atTime = [(-1,-4),(4,4),(3,4),(2,4)] := by
  decide +kernel

def crossPocket : Pocket :=
  ⟨7,3,5,4,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

example : crossPocket.path.len+1 = 142 ∧ crossPocket.area = 12 ∧ crossPocket.waste = 15 := by
  rw [crossPocket.length]
  decide +kernel

end Check

namespace Check

def twoLabels : Strip.Line where
  label i := i+1
  gap i := if i = 0 then 2 else 1
  positive _ := by omega
  space _ := by split <;> decide

example : twoLabels.x 2 = 17 ∧ twoLabels.time 2 = 31 ∧
    (twoLabels.text 2).pos 0 = 3 ∧ (twoLabels.text 2).pos 1 = 16 ∧
    (twoLabels.text 2).mirror.pos 0 = 18 ∧ (twoLabels.text 2).mirror.pos 1 = 1 := by
  decide +kernel

example : [0,2,14,15,31].map (twoLabels.row true false 2).atTime =
    [(0,1),(2,1),(8,1),(9,1),(17,1)] ∧
    [0,16,17,29,31].map (twoLabels.row false true 2).atTime =
    [(17,0),(9,0),(8,0),(2,0),(0,0)] := by decide +kernel

example : Patch.c 0 8 = 1208 ∧ Patch.c 1 8 = 1336 ∧ Patch.c 2 8 = 1464 ∧
    Patch.c 2 9 = 1640 ∧ (Patch.text 2 8).s = 2848 := by decide +kernel

end Check

namespace Check

-- Tightest legal gaps between the patch rows. B uses the other row first.
def tight : Patch.Schedule 1 where
  p := 0
  a := 343
  b := 622
  ar := 933
  pr := 1212
  br := 1555
  s := 1865
  over := by decide +kernel
  out := by decide +kernel
  mid := by decide +kernel
  west := by decide +kernel
  back := by decide +kernel
  stop := by decide +kernel

example : [((2,0),true),((0,0),true),((1,0),false),
    ((0,0),false),((2,0),false),((1,0),true)].map tight.table.pos =
    [11,354,633,934,1213,1556] ∧
    [tight.X,tight.G,tight.Y₁,tight.Y₂] = [1,1,1,1] := by decide +kernel

def placedTight : tight.Placed tight.table :=
  ⟨Triples.selfInsert _,rfl,fun z _ _ => ⟨z,rfl⟩⟩
example : placedTight.three.frame.volume = 0 := by
  have h := placedTight.three.volume
  rw [placedTight.gaps.2.1,show tight.G = 1 by decide +kernel] at h
  omega

end Check

namespace Check
def oneStep : Patch.Gaps := ⟨0,1,1,1,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩

example : (oneStep.clock 1).p = tight.p ∧ (oneStep.clock 1).br = tight.br ∧
    (oneStep.clock 1).s = tight.s := by decide +kernel

def testThree := Patch.sample ordinaryEight (by decide +kernel)
example : testThree.clock.X + testThree.clock.Y₁ + testThree.clock.Y₂ =
    6*ordinaryEight.R+6*ordinaryEight.K-4012 := by
  rw [testThree.sum]
  decide +kernel

example : testThree.empty_fits.roof.Sized ordinaryEight.E ordinaryEight.R :=
  testThree.empty_fits.sized
end Check

namespace Check
open Slots
-- Even with repeated synchronization symbols, attaining the ceiling
-- must recover a same-index link for each individual anchor.
theorem matched {k : ℕ} {S : GuardScale k} {A : Patch.Anchors S} {I : A.Insert}
    {D : DiskLabels} {C : D.Catalog} (U : I.Disks C) (f : Fold U.valid.host.word)
    (tightScore : f.score = ceiling U.valid.host.word) (b : Bool) (i : ℕ) (hi : i < A.n b) :
    ∃ e, (U.wall b).chosen f i = some e := by
  obtain ⟨_,_,_,h⟩ := U.registered (f := f) (by rw [tightScore,Nat.sub_self,mul_zero]; exact S.live)
  rw [tightScore,Nat.sub_self,mul_zero] at h
  have z : ((U.wall b).bad f).card = 0 := by cases b <;> omega
  apply (Wall.chosen_iff (W := U.wall b) hi).mp
  rw [Finset.card_eq_zero.mp z]
  simp

#print axioms matched
end Check

namespace Check
open Slots
variable {k n : ℕ} {S : GuardScale k} {A : Patch.Anchors S} {I : A.Insert}
    {D : DiskLabels} {C : D.Catalog} {M m T q : ℤ} {U : I.Disks C}

-- The floor start is inclusive. A disk ending exactly at the first
-- left socket is protected even in this boundary case.
example (F : U.FloorData n M m T q) (x : C.Id) (atCut : U.first x + (C.text x).s = F.run.cut) :
    F.plan.floor.start = (U.item x).lo.val ∧ F.plan.zone (U.item x) := by
  refine ⟨?_,F.zone x⟩
  change U.anchors.zero - F.run.cut = _
  have := U.clock x
  omega

-- At least three steps of slack remain on either end, even if a
-- marker uses the first or last available triple position.
example {α β : Type} [Fintype α] {B : Triples α} {R : Triples β}
    (J : R.Insert B) {a : β} {i : Idx B.word} (h : i ∈ block B.word (J.mark a)) :
    i ≠ J.lo ∧ i ≠ J.hi := by
  have := J.strict h
  constructor <;> intro e <;> have := congrArg Fin.val e <;> omega
end Check

namespace Check
def timingData (n : ℕ) (pos : 1 ≤ n) : Patch.Dimensions :=
  ⟨n,147*n,⟨Code.palette,1,1,by decide,.plain⟩,pos,le_rfl,le_rfl⟩

-- The first instance has no dummy row. The next one needs exactly one.
example : (timingData 1 (by decide)).q = 47 ∧ (timingData 2 (by decide)).q = 95 ∧
    (timingData 1 (by decide)).cells = 1489999 := by decide +kernel

-- Test the row at greatest lift and maximum phase simultaneously.
example (P : Patch.Dimensions) : 2 ∣ approachExtra P.M (P.lift 1) 4 ∧
    approachExtra P.M (P.lift 1) 4 < 5*P.M ∧
    2*P.lift 1+10 < P.step/5-P.step/8 := by
  have h := P.phaseRoom (i := 1) (by omega) (p := 4) (by decide) le_rfl
  exact ⟨h.1,h.2.2,(P.detourRoom (i := 1) (by omega)).2⟩
end Check

namespace Check
-- One clause and the maximum number of columns. There are 24
-- singleton right turns, 23 left, then 100 anchors on each side.
example : let P := timingData 1 (by decide)
    P.count true = 271 ∧ P.count false = 123 ∧ P.atTurn 0 = 147 ∧
    P.atTurn 47 = 23 ∧ P.atTurn 48 = 171 ∧
    P.turn false 122 = 47 ∧ P.turn true 270 = 48 := by decide +kernel

-- Check both directions on the parity boundary with a dummy row.
example : let P := timingData 2 (by decide)
    P.copies 94 = 1 ∧ P.copies 95 = 200 ∧ P.copies 96 = 200 ∧
    P.turn true (P.atTurn 94) = 94 ∧ P.turn true (P.atTurn 96+199) = 96 := by decide +kernel
end Check

namespace Check
open Patch.Dimensions
-- Passing the middle test includes different disk words in the two
-- readings. The test being entered is excluded in both.
example : RowClock.prior true (1 : Fin 3) = {0} ∧
    RowClock.prior false (1 : Fin 3) = {2} ∧
    RowClock.prior false (2 : Fin 3) = ∅ := by decide +kernel

-- Both clamps and the linear part of the advancing schedule.
example : advanceOffset 0 0 = 104 ∧ advanceOffset 0 10 = 142 ∧
    advanceOffset 1 22 = 396 ∧ literalOffset 0 true = -25 ∧
    literalOffset 2 false = 425 := by decide +kernel
end Check

namespace Check
open Formula
-- Two identical clauses share both variable gaps. Their advancing
-- groups must still be disjoint and lie before the next literal.
def twoEqual : Formula 3 2 := fun _ => ⟨⟨0,true⟩,⟨1,false⟩,⟨2,true⟩⟩

theorem tiesBroken :
    twoEqual.numbering (.inr (0,0,22),2) < twoEqual.numbering (.inr (1,0,0),0) ∧
    twoEqual.numbering (.inr (1,0,22),2) < twoEqual.numbering (.inl (twoEqual.rootVar 1 1),0) := by
  constructor <;> apply twoEqual.earlier <;> decide +kernel

example : testIndex true (.inl 0) = 0 ∧ testIndex false (.inl 0) = 48 ∧
    testIndex false (.inr (0,22)) = 25 ∧ testIndex true (.inr (1,0)) = 25 ∧
    testIndex true (.inl 2) = 48 := by decide +kernel

#print axioms tiesBroken
end Check

namespace Check
open Patch.Dimensions
variable {P : Patch.Dimensions} (R : P.Rail)

-- The ordinary row just before the floor has its far foot ten
-- steps before the first socket of the repeated left turn.
example (r : P.Lane) (h : r.i = P.q) :
    R.rowBase (r.i-1)+R.rowLen (r.i-1)+10 = R.cut := by
  rw [←R.rise,Nat.sub_add_cancel r.valid.1,h]
  rfl

example : R.tick false (P.stem false) = R.cut ∧
    R.tick true (P.stem true) = R.cut + P.turns.cross P.M P.T P.q := by
  rw [R.endEq (f := false) le_rfl,R.endEq (f := true) le_rfl,
    P.groupZero,P.groupZero,add_zero,add_zero,R.left]
  exact ⟨rfl,rfl⟩
end Check

namespace Check
open Patch Formula

-- The repeated clause test uses an even clause count and a dummy row.
def params : GapParameters := ⟨2,8,by decide,by decide⟩
theorem sortedPair : twoEqual.Sorted := by
  intro i
  fin_cases i <;> decide +kernel

def pairHost := params.host twoEqual (by decide) sortedPair

example : pairHost.P.q = 95 ∧ pairHost.period = 30976 ∧
    (pairHost.rows ⟨94,by decide⟩).n = 0 := by decide +kernel

example : Isolated pairHost.word := pairHost.isolated

example (f : Fold pairHost.word) (h : highScore f params.K) :
    failures twoEqual (pairHost.decode f) = ∅ := by
  have bd : twoEqual.Bounded params.d :=
    ⟨params.degree,fun _ => (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact le_rfl)⟩
  have u : 8*(failures twoEqual (pairHost.decode f)).card < 2 :=
    params.transfer twoEqual (by decide) sortedPair bd f h
  exact Finset.card_eq_zero.mp (by omega)
end Check

namespace Check
open Formula

def failBoth : Assignment 3 := ![false,true,false]
def thirdOnly : Assignment 3 := ![false,true,true]
def firstAndThird : Assignment 3 := ![true,true,true]

example : twoEqual.skip failBoth (lead 0) = true ∧
    twoEqual.skip failBoth (0,.inl (.inl 1)) = false ∧
    twoEqual.phase thirdOnly (lead 1) = 4 ∧
    twoEqual.phase firstAndThird (lead 0) = 0 ∧
    twoEqual.phase thirdOnly (1,.inr (1,22)) = 0 := by decide +kernel

example : (pairHost.released failBoth).card = 2 := by
  exact (pairHost.releaseCount failBoth).trans
    (show (failures twoEqual failBoth).card = 2 by decide +kernel)

example : pairHost.released thirdOnly = ∅ := by
  exact Finset.card_eq_zero.mp ((pairHost.releaseCount thirdOnly).trans
    (show (failures twoEqual thirdOnly).card = 0 by decide +kernel))

example : pairHost.cellAt failBoth (lead (0 : Fin 2)) ∉ pairHost.raised failBoth := by
  intro h
  exact (show ¬twoEqual.skip failBoth (lead 0) = false by decide +kernel)
    ((pairHost.high_iff failBoth (lead (0 : Fin 2))).mp h)
end Check

namespace Check
open Patch
def bump : Detours := ⟨-5,4,-2,-3,4,by decide,by decide,by decide,by decide⟩

example : bump.run.len = 13 ∧ bump.run.atTime 2 = (-3,-2) ∧
    bump.run.atTime 3 = (-3,-1) ∧ bump.run.atTime 4 = (-2,-1) ∧
    bump.run.atTime 5 = (-2,-2) ∧ bump.run.atTime 6 = (-1,-2) ∧
    bump.run.atTime 9 = (0,-2) ∧ bump.run.finish = (4,-2) := by decide +kernel

-- The first test keeps its clock through its final port, even on a release.
example (A : Single) (a : Assignment A.v) (i : Fin A.n) :
    let u := Formula.lead i
    let r := A.lane u
    let j := A.cellAt a u
    (A.cross a r j).atTime (Dimensions.Cell.half A.P-A.P.port+A.P.lift r.i+
      (A.C.text (A.testDisk u)).s) = (A.testRun a u).finish := by
  dsimp only
  have h := A.crossAt a (A.lane (Formula.lead i)) (A.cellAt a (Formula.lead i))
    (u := Formula.lead i) ⟨rfl,rfl⟩ (Int.natCast_nonneg _) le_rfl
  rw [h,Route.finish,(A.testSame a (Formula.lead i)).2.2]
end Check

namespace Check
open Patch

variable (A : Single) (a : Assignment A.v)

-- The first row starts on the right and the last ordinary one
-- finishes ten steps before the left group. All rows include both leads.
example (t : Fin A.P.q) (e : t.val+1 = A.P.q) :
    (A.rowRun a t).finish = (-A.P.outward A.P.q+10,-1) := by
  have l : Dimensions.side A.P.q = false := by
    simp only [Dimensions.side,decide_eq_false_iff_not]
    have := A.P.counts
    omega
  rw [(A.endpoints a t).2,e,Dimensions.innerFoot,A.P.turnX_eq (Nat.le_succ _)]
  simp only [l,Bool.false_eq_true,ite_false]

example (u : Formula.Request A.n) :
    (A.rowRun a (A.rowOf u)).atTime
        ((A.U.first (A.testDisk u) : ℤ)-A.rail.rowBase (A.rowOf u)) =
      (A.diskRun a (A.testDisk u)).start := by
  simpa only [add_zero,Route.start] using A.rowTest a u (s := 0) le_rfl (Int.natCast_nonneg _)
end Check

namespace Check
open Patch
variable (A : Single) (a : Assignment A.v)

-- Follow the clock all the way to the first right group socket.
example : A.rail.legTime A.P.q+(A.leg a A.P.q).len+10 = A.rail.group true := by
  rw [A.legLength,← A.rail.legStep le_rfl,A.rail.lastTime]

example (t : Fin A.P.q) {z : Site} (m : A.P.floorPath.visits z) :
    ¬(A.rowRun a t).visits z := A.floorRow a m t

end Check

namespace Check
open Patch
variable {P : Dimensions} (R : P.Rail)

-- Check the first site of each lower marker at its word index.
example (a : P.anchors.Key) :
    (P.lowerPiece a.1 a.2).atTime ((R.J.data.pos a : ℤ)-1-R.lowerStart a.1 a.2) =
      P.markAt a.1 false a.2 0 := by
  have h : 0 ≤ Strip.steps (P.anchors.tag a) := by unfold Strip.steps; omega
  simpa only [add_zero] using (R.pairedRead a le_rfl h).1.2.2

-- The physical turn ends exactly at the next row time.
example (t : ℕ) (h : t ≤ P.q) :
    R.turnStart t+(P.turnPath t).len+R.legLen t = R.turnStart (t+1) := by
  rw [R.afterTurn,R.afterLeg h]

end Check

namespace Check
open Patch

variable (A : Single) (a : Assignment A.v)

example : A.rail.base-10+(A.backPath a).len = (A.rail.J.data.s : ℤ) := by
  have e := A.backLen a
  rw [Single.serpStart,Dimensions.Rail.turnStart,A.rail.firstTime] at e
  change _ = (A.rail.finish.toNat : ℤ)
  have h := A.rail.finalRange true
  rw [Int.toNat_of_nonneg (by omega),e]

example (u : Formula.Request A.n) (k : A.testDisk u ∉ A.released a)
    {s : ℤ} (l : 0 ≤ s) (r : s ≤ (A.C.text (A.testDisk u)).s) :
    (A.backPath a).atTime ((A.U.first (A.testDisk u) : ℤ)-A.serpStart+s) =
      ((A.pose a).path (A.testDisk u) (A.U.facing (A.testDisk u))).atTime s :=
  (A.backTest a u l r).2.2.trans (A.runAt a _ k s)

end Check

namespace Check
open Patch

variable (A : Single) (a : Assignment A.v)

-- The inserted route can itself be read as an unrestricted fold.
example (w : Word) (n : (w.length : ℤ) = (A.rail.J.data.s : ℤ)+1) : Fold w :=
  (A.insertPath a).fold w (by rw [A.insertSize,n])

-- Check the last terminal of every disk, without assuming retention.
example (x : A.C.Id) :
    (A.insertPath a).atTime ((A.U.first x : ℤ)+(A.C.text x).s) =
      (A.diskRun a x).finish := by
  rw [Route.finish,A.runLength]
  exact (A.insertDisk a x (Int.natCast_nonneg _) le_rfl).2.2
end Check

namespace Check
open Patch
variable (A : Single) (a : Assignment A.v)

-- Read the first terminal of each retained disk after insertion,
-- the sweep, reversal and both vertical leads.
example (x : A.C.Id) (k : x ∉ A.released a) :
    (A.middlePath a).atTime ((A.U.start x : ℤ)-A.middleStart) =
      ((A.framePose a).path x (A.U.layout.rev x)).start := by
  simpa only [add_zero,Route.start] using
    (A.middleDisk a x k (s := 0) le_rfl (Int.natCast_nonneg _)).2.2

private theorem returnA {k : ℕ} (M : Schedule k) : M.start 0 true = M.ar := rfl

example : A.middleStart+(A.middlePath a).len = A.rail.J.M.start 0 true := by
  rw [returnA,A.middleClock]

end Check

namespace Check
open Patch
variable (A : Single) (a : Assignment A.v)

-- Both B and A rows must have exactly the right amount of time
-- between the constructed connectors.
example : A.P.outwardStart A.rail.J.data.s+A.P.outwardWall.len+
    ((text 1 A.P.k).s : ℤ) = A.middleStart := by
  have e (M : Schedule A.P.k) :
      M.finish 1 false = M.b+(text 1 A.P.k).s := rfl
  rw [A.P.outwardClock,Single.middleStart,e,Int.natCast_add]

example : A.middleStart+(A.middlePath a).len+((text 0 A.P.k).s : ℤ) =
    A.P.returnStart A.rail.J.data.s := by
  have e (M : Schedule A.P.k) :
      M.finish 0 true = M.ar+(text 0 A.P.k).s := rfl
  rw [A.middleClock,Dimensions.returnStart,e,Int.natCast_add]

end Check

namespace Check
open Patch
variable (P : Dimensions) (n : ℕ)

-- Enter the rotated B patch on the inner row, leave on its outer one.
example : P.outwardWall.finish = (P.guardRow 1 false).start :=
  P.outwardEnds.2.trans P.southEnds.1.symm

example : P.farWall.finish = (P.guardRow 1 true).start :=
  P.farEnds.2.trans P.southEnds.2.2.1.symm

example : (P.guardRow 1 true).finish = P.outgoing.path.start :=
  P.southEnds.2.2.2.trans P.outgoing.start.symm

example : P.incoming.path.len+(P.guardRow 2 true).len+P.overpass.path.len =
    (P.anchors.schedule n).a := by
  rw [P.incomingClock n,P.guardLen,P.overheadClock]

end Check

namespace Check
open Patch
variable (A : Single) (a : Assignment A.v)

-- Actual common path of the patch scene and the marker and disk drawing.
example : A.rail.J.M.Scene (A.tourDrawing a).path := A.tourScene a

example (x : A.C.Id) (k : x ∉ A.released a) :
    (A.tour a).all.path.atTime (A.U.start x) =
    ((A.framePose a).path x (A.U.layout.rev x)).start := by
  simpa only [add_zero,Route.start] using
    (A.tourDisk a x k (s := 0) le_rfl (Int.natCast_nonneg _)).2.2

example (b : A.P.anchors.Key) (f : Bool) :
    (A.tour a).all.path.atTime ((A.rail.J.text.pos (b,f) : ℤ)-1) =
      A.P.markerSite b f 0 := by
  have h : 0 ≤ Strip.steps (A.P.anchors.tag b) := by unfold Strip.steps; omega
  simpa only [add_zero] using (A.tourMark a b f le_rfl h).2.2

end Check

namespace Check
open Patch
variable {v n : ℕ} (G : GapParameters) (F : Formula v n) (live : 1 ≤ n) (sorted : F.Sorted)

-- On the actual generated binary word. No drawing or incidence input.
example (a : Assignment v) (h : ∀ i, (F i).trueAt a) :
    ∃ f : Fold (G.word F live sorted), f.score = ceiling (G.word F live sorted) := by
  have e : failures F a = ∅ := by
    ext i
    simp [failures,h]
  exact ⟨(G.host F live sorted).realize a,((G.host F live sorted).perfect a e).1⟩

example (bound : F.Bounded G.d) (far : F.Far G.g) (f : Fold (G.word F live sorted)) :
    f.score < ceiling (G.word F live sorted) :=
  f.le_optimum.trans_lt (G.no F live sorted bound far).strict

example (bound : F.Bounded G.d) (f : Fold (G.word F live sorted)) (h : Approx f 1 G.K)
    (promise : (∃ a, failures F a = ∅) ∨ F.Far G.g) :
    highScore f G.K ↔ ∃ a, failures F a = ∅ := by
  have d := G.distinguish F live sorted bound f h
  exact ⟨fun t => promise.resolve_right (fun u => d.2 u t),d.1⟩

end Check

namespace Check
variable {n : ℕ} (C : Coloring n)

-- Distinct levels cannot exchange markers, even at equal local rank.
example (x y : Fin n) (e : C.level x ≠ C.level y) : C.paint x.val ≠ C.paint y.val :=
  fun h => e (C.equal h).1

-- Within a short local list, the first period has no off-index matches.
example (j : Fin C.t) (a b : Fin (C.members j).card)
    (lt : a.val < b.val) (short : b.val < C.p) :
    C.paint (C.index j a).val ≠ C.paint (C.index j b).val := by
  intro h
  obtain ⟨k,e⟩ := C.repeatAt lt h
  cases k with
  | zero => rw [Nat.zero_mul] at e; omega
  | succ k => rw [Nat.succ_mul] at e; omega

end Check

namespace Check
open Patch
variable {t : ℕ} (G : GapParameters) (B : Batch t)

-- If all tests pass, the same fold yields a good copy on every level.
example (bound : ∀ i, (B.F i).Bounded G.d)
    (sat : ∀ i, ∃ a, failures (B.F i) a = ∅)
    (f : Fold (G.batchWord B)) (near : Approx f 1 (G.weights t).denom) :
    ∀ j, ∃ c, G.g*(failures (B.F j) (G.candidate B f j c)).card < B.m j :=
  fun j => G.good B bound f near j (fun i _ => sat i)

-- The denominator is fixed before the sizes of the input formulas.
example : 0 < (G.weights t).denom := Nat.zero_lt_succ _

end Check

namespace Check
-- Period one on the physical list. The palette separates local labels.
def coloredLabels : DiskLabels :=
  ⟨6,1,1,by decide,⟨3,fun i => ⟨i%4,Nat.mod_lt i (by decide)⟩⟩⟩

example : coloredLabels.label (0 : Fin 1) 0 0 ≠ coloredLabels.label (0 : Fin 1) 1 0 ∧
    coloredLabels.label (0 : Fin 1) 0 0 = coloredLabels.label (0 : Fin 1) 4 0 ∧
    coloredLabels.label (0 : Fin 1) 3 3 = coloredLabels.bound := by decide +kernel
end Check

namespace Check
open Source
def chooseExample (s : Sense) : Source.Task ℕ := ⟨s,fun x => decide (1 ≤ x ∧ x ≤ 10),id,5,rfl⟩

-- Unsuccessful calls and infeasible extrema cannot defeat a valid result.
example : (chooseExample .maximize).select [some 11,none,some 8,some 0] = 8 ∧
    (chooseExample .minimize).select [some 0,some 8,some 3,none] = 3 ∧
    (chooseExample .minimize).select [none,some 11,some 0] = 5 := by decide +kernel

-- In the zero-value case the coarse maximizer already optimizes.
example (r : Ratio) {R y z : ℕ} (b : Ratio.baseline .maximize R 0 z) :
    r.within .maximize y z := by
  simp [Ratio.baseline] at b
  simp [Ratio.within,b]
end Check

namespace Check
example {n : ℕ} (C : CubicHP.Amplify.Circuit n) (f : Fold (Source.Decision.target C))
    (near : Approx f 1 Source.Ternary.gap.K) :
    Source.Decision.sat C → C.run (Source.Decision.extract C f) = true :=
  fun h => Source.Decision.witness C f ((Source.Decision.test C f near).mpr h)
end Check

namespace Check
open TriAPX.Binary

example : parse [1,0,0,1,0,1] = some [(1,1),(-1,-1)] := by decide +kernel
example : parse [1,1,0] = none ∧ parse [0,1] = none := by decide +kernel

-- Returning to the first vertex is a collision.
example : (hp [1,0,1]).feasible [1,0,0,1,0,1] = false := by decide +kernel
-- Moving horizontally, then vertically, makes a noncovalent diagonal bond.
example : (hp [1,0,1]).feasible [0,0,0,0,1,0] = true ∧
    (hp [1,0,1]).value [0,0,0,0,1,0] = 1 := by decide +kernel
example : (hp []).feasible [] = true ∧ (hp [0]).feasible [] = true ∧
    (hp [0,1]).feasible [] = false := by decide +kernel
end Check

namespace Check
-- An empty NP witness must not be confused with the dummy seed.
example {α : Type} {enc : α → List Bool} {L : α → Prop}
    (V : TriAPX.Decision.Verifier enc L) (x : α)
    (b : V.run (enc x) [] = true) :
    (CubicHP.Machine.source V.algorithm (V.input x)).test 2 1 1
      (TriAPX.Decision.digits [false]) = true ∧
    (CubicHP.Machine.source V.algorithm (V.input x)).test 2 1 1 [] ≠ true := by
  rw [Ne,V.hit x 1 (by decide),V.hit x 1 (by decide),TriAPX.Decision.binary_digits]
  exact ⟨⟨Nat.succ_pos _,by decide,b⟩,fun h => Nat.lt_irrefl 0 h.2.1⟩
end Check

namespace Check
-- A triple with tag two carries a five-H block between the two singleton Hs.
example : ∀ j : Fin 16, TriAPX.Program.inTriple 0 j.val 0 2 ↔
    j.val ∈ ([0,3,5,7,9,11,14] : List ℕ) := by
  unfold TriAPX.Program.inTriple TriAPX.Program.covered
  decide +kernel
end Check

namespace Check
-- The variables outside the clause must not add supply columns.
def sparse : Formula 10 1 := fun _ => ⟨⟨0,true⟩,⟨2,false⟩,⟨9,true⟩⟩
example : sparse.live.card = 3 := by decide +kernel
example : Fintype.card sparse.ColumnId = 147 := by
  rw [Formula.column_count]
  decide +kernel
end Check

namespace Check
open TriAPX.Slots
-- At size one the same physical tag reappears on its return visit.
example : (List.finRange 8).map (fun i => Family.tag 0 1 (TriAPX.Slots.strip 1 i)) =
    [17,1,25,17,9,25,9,1] := by decide +kernel
end Check

namespace Check
open TriAPX.Program
-- Unequal mask weights leave the last selected position unmatched.
def leftMask : Mask 4 := fun i => if i.val = 1 then 0 else 1
def rightMask : Mask 4 := fun i => if i.val % 2 = 0 then 0 else 1
example : matchesOf leftMask rightMask = {(0,1),(2,3)} := by decide +kernel
example : TriAPX.Code.serial leftMask = 11 ∧ TriAPX.Code.serial rightMask = 5 := by
  rw [TriAPX.Code.serial_sum,TriAPX.Code.serial_sum]
  decide +kernel
example : TriAPX.Code.width 0 = 1 ∧ TriAPX.Code.width 8 = 4 := by decide +kernel
end Check

namespace Check
open TriAPX.Program
-- Two clauses require a final empty lane. Inspect both row boundaries.
example : testsAt 2 46 = 1 ∧ testsAt 2 47 = 49 ∧ testsAt 2 94 = 0 ∧ budgetAt 2 94 = 0 ∧
    slotAt 2 0 48 = 189 ∧ slotAt 2 46 0 = 95 ∧
    slotAt 2 47 48 = 94 ∧ slotAt 2 93 0 = 0 := by decide +kernel
end Check

namespace Check
-- Restate the corollary without the private shorthand for the gap,
-- including both quantifiers over all feasible folds and the tape map.
open NPComplete.CookLevin CubicHP.Machine
theorem binaryGap : ∃ k : ℕ, 1 < k ∧ ∀ {α : Type} (enc : α → Tape) (L : α → Prop),
    InNP enc L → ∃ g : α → Word, Poly enc (binary ∘ TriAPX.Binary.bits) g ∧ ∀ x,
      Isolated (g x) ∧ 0 < ceiling (g x) ∧
      2*ceiling (g x) + (starts (g x)).card = 4*(hs (g x)).card ∧
      (L x → ∃ f : Fold (g x), f.score = ceiling (g x)) ∧
      (¬L x → ∀ f : Fold (g x), k*f.score ≤ (k-1)*ceiling (g x)) := by
  obtain ⟨k,p,h⟩ := TriAPX.Decision.fixedGap
  refine ⟨k,p,?_⟩
  intro α enc L m
  obtain ⟨g,t,s⟩ := h enc L m
  refine ⟨g,t,fun x => ?_⟩
  obtain ⟨i,c,e,y,n⟩ := s x
  refine ⟨i,c,e,?_,fun q f => (Nat.mul_le_mul_left k f.le_optimum).trans (n q)⟩
  intro q
  obtain ⟨f,a⟩ := optimum_attained (g x)
  exact ⟨f,a.trans (y q)⟩
#print axioms binaryGap
end Check

namespace Check
-- A missing middle width contributes no addresses. The last level
-- resumes immediately after both copies of the first.
def demoIndex : CopyIndex 3 := ⟨![2,4,1],![3,0,2]⟩
example : demoIndex.size = 8 := by
  rw [CopyIndex.count,Fin.sum_univ_three]
  decide +kernel
example : demoIndex.level (demoIndex.loc 2 ⟨0,by decide +kernel⟩ ⟨1,by decide +kernel⟩) = 2 :=
  demoIndex.same ..
end Check

namespace Check
open TriAPX.Binary
-- The first two bits 11 are forbidden for both signs.
example : ¬ filled [1,1,0] 1 := by unfold filled; decide +kernel
example : ¬ filled [1,1,1] 1 := by unfold filled; decide +kernel
example : ¬ filled [1,0,1,0] 1 := by unfold filled; decide +kernel
example : passes [H,P,H] [1,0,0,0,0,1] := by unfold passes filled; decide +kernel
example : ¬ passes [H,P,H] [0,1,0,0,1,1] := by unfold passes filled; decide +kernel
example : passes [] [] := by unfold passes filled; decide +kernel
end Check

namespace Check
open TriAPX.Program
def twoBlocks : Word := [P,H,P,H,P,H,P,P,H,P,H,P]
example : (rewind (w := twoBlocks) ⟨5,by decide⟩ 6).val = 1 := by decide +kernel
example : (rewind (w := twoBlocks) ⟨10,by decide⟩ 11).val = 8 := by decide +kernel
example : (rewind (w := twoBlocks) ⟨7,by decide⟩ 8).val = 1 := by decide +kernel
example : (rewind (w := twoBlocks) ⟨0,by decide⟩ 1).val = 0 := by decide +kernel
end Check

namespace Check
open NPComplete.CookLevin CubicHP.Machine CubicHP.Ratios CubicHP.BinarySource
-- Independently spell out each machine, every unrestricted fold and
-- both directions of the approximation guarantee. No TriAPX reduction
-- predicates or intermediate formulas occur in the statement.
theorem everyWalk (T : Task) (A : T.Approximation) :
    ∃ (g : {q : ℚ // 1 < q} ≃o {q : ℚ // 1 < q})
      (w : Factor → T.Input → Candidate)
      (s : Factor → T.Input → Candidate → Candidate),
    Nonempty (TM0Computable request request g) ∧
    Nonempty (TM0Computable request request g.symm) ∧
    Nonempty (TM0Computable (fun p : Factor × T.Input =>
      pairBits (request p.1) (T.enc p.2)) binary (fun p => w p.1 p.2)) ∧
    Nonempty (TM0Computable (fun p : Factor × T.Query =>
      pairBits (request p.1) (T.pair p.2)) binary (fun p => s p.1 p.2.1 p.2.2)) ∧
    ∀ r : Factor,
      Nonempty (TM0ComputableInPolyTime T.enc binary (w r)) ∧
      Nonempty (TM0ComputableInPolyTime T.pair binary (fun p => s r p.1 p.2)) ∧
      ∀ x : T.Input,
      let u := TriAPX.Binary.word (w r x)
      (∀ i ∈ hs u, 0 < i.val ∧ i.val + 1 < u.length) ∧
      (∀ i ∈ hs u, ∀ j ∈ hs u, i.val+1 ≠ j.val) ∧
      (∀ y, T.feasible x.val (s r x y) = true) ∧
      ∀ f : Fold u, (∀ f' : Fold u, (f'.score : ℚ) ≤ (g r).val * f.score) →
        let z := s r x (TriAPX.Binary.encode f)
        ∀ y, T.feasible x.val y = true →
        if T.maximize then (T.value x.val y : ℚ) ≤ r.val * T.value x.val z
        else (T.value x.val z : ℚ) ≤ r.val * T.value x.val y := by
  obtain ⟨F,_,e,h⟩ := TriAPX.Binary.unrestricted T A
  refine ⟨F.ratio,F.target,F.solution,e.ratio,e.inverse,e.target,e.solution,fun r =>
    ⟨e.target_time r,e.solution_time r,fun x => ?_⟩⟩
  obtain ⟨a,_,v,b⟩ := h r x
  refine ⟨a.capped,a.sep,v,fun f n => ?_⟩
  obtain ⟨f',t⟩ := optimum_attained (TriAPX.Binary.word (F.target r x))
  exact (b f (by rw [← t]; exact n f')).2

#print axioms everyWalk
end Check
