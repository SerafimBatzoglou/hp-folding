import FccHP

/-! Tiny folds distinguishing FCC triangles, free ends, mark multiplicity
and the exclusion of backbone HH edges. -/
open FccHP FccHP.Letter

private def triangle (a b c : Letter) : Fold [a,b,c] where
  pos i := if i.val = 0 then (0,0,0) else if i.val = 1 then (1,1,0) else (1,0,1)
  lattice := by
    intro i
    split_ifs <;> decide
  unique := by
    intro i j e
    have x : i.val < 3 := i.isLt
    have y : j.val < 3 := j.isLt
    apply Fin.ext
    dsimp only at e
    split_ifs at e <;> simp at e <;> omega
  step := by
    intro i j h
    have x : i.val < 3 := i.isLt
    have y : j.val < 3 := j.isLt
    split_ifs <;> first | omega | decide

example : (triangle H P H).score = 1 := by decide +kernel
example : (triangle H H H).score = 1 := by decide +kernel
example : (triangle P H P).score = 0 := by decide +kernel
example : (line [H,P,H]).score = 0 := by decide +kernel
example : (line []).score = 0 := by decide +kernel
example : marksCount [H,P,H] = 2 ∧ doubleCount [H,P,H] = 1 ∧ runs [H,P,H] = 2 := by
  decide +kernel
example : (triangle H P H).deficit = 35 := by
  have eq := (triangle H P H).budget
  have e : (triangle H P H).score = 1 ∧ (hs [H,P,H]).card = 2 ∧
      marksCount [H,P,H] = 2 ∧ doubleCount [H,P,H] = 1 ∧ runs [H,P,H] = 2 := by
    decide +kernel
  omega

#print FccHP.Fold
#print FccHP.Fold.score
#print FccHP.dirs
#print FccHP.Approx

/- At the middle H, the prefix starts one site to its right. Its first
letter is included and its final letter may be the last in the word. -/
private abbrev okWord : Word := [H,H,H,P,H,P,H]
private abbrev shortWord : Word := [H,H,H,P,P,H,H]

example : Prefix 5 (1 : Idx okWord) := by
  constructor
  · unfold Center
    decide +kernel
  · decide
  · decide +kernel

example : (1 : Idx okWord) ∈ prefixSeeds okWord 6 := by
  classical
  unfold prefixSeeds
  refine Finset.mem_filter.mpr ⟨by decide,by unfold Center; decide,?_⟩
  exact fun h => (by decide : ¬ (1 : Idx okWord).val + 6 < okWord.length) h.room

example : (1 : Idx shortWord) ∈ prefixSeeds shortWord 5 := by
  classical
  unfold prefixSeeds
  refine Finset.mem_filter.mpr ⟨by decide,by unfold Center; decide,?_⟩
  intro h
  have e := h.step 3 4 (by decide) (by decide) (by decide)
  exact (by decide : (4 : Idx shortWord) ∉ alt (3 : Idx shortWord)) e

/- Endpoint prefixes may meet exactly at the cut without overlapping.
The same length test rejects a missing fourth letter. -/
private abbrev exactArm : Word := [H,P,H,P]

example : LongTip 2 (0 : Idx exactArm) ∧ LongTip 2 (3 : Idx exactArm) := by
  constructor <;> constructor
  all_goals first
    | unfold Tip; decide +kernel
    | decide +kernel
    | intro n h
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl <;> decide +kernel

example : ¬ LongTip 2 (0 : Idx [H,P,H]) := by
  intro h
  have a := h.room
  rw [ite_eq_left (by decide)] at a
  exact (by decide : ¬ (0 : Idx [H,P,H]).val + 2*2 ≤ [H,P,H].length) a

/- An actual complete piece begins at the P end, in either sequence
direction. A shorter global cap rules it out even at an inner site. -/
private def backPiece : Piece exactArm 2 4 where
  start := 3
  half := 2
  pos := by decide
  long := by decide
  bound := by decide
  run := by
    constructor
    · unfold Tip; decide +kernel
    · decide +kernel
    · intro n h
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl <;> decide +kernel
  white := by decide +kernel
  black := by decide +kernel
  stop := by unfold Tip; decide +kernel

example : Complete 2 4 (1 : Idx exactArm) :=
  fun _ => ⟨backPiece,by decide +kernel⟩

example : ¬ Complete 2 3 (1 : Idx exactArm) := by
  intro h
  obtain ⟨b,_⟩ := h ⟨0,by decide +kernel⟩
  have := b.bound
  have := b.long
  omega

example : ¬ Complete 1 6 (0 : Idx [H,P,H]) := by
  intro h
  obtain ⟨b,e⟩ := h ⟨1,by decide +kernel⟩
  have w := b.white
  have one := b.run.one
  have table : ∀ i : Idx [H,P,H], i ∉ hs [H,P,H] → ¬ Tip i := by unfold Tip; decide +kernel
  exact table _ w one

/- Wrap both ways at the cuts of a one-bit seven-lane packet. -/
private def firstArm : Tag 216 := ⟨0,false⟩
private def finalArm : Tag 216 := ⟨214,true⟩
example : firstArm.target = finalArm ∧ finalArm.target = firstArm := by decide +kernel
example : firstArm.label.val = 215 ∧ firstArm.flip.label.val = 0 := by decide +kernel
example : (Alphabet.seven 1 (by decide)).half firstArm = 7375 := by decide +kernel
example : Alphabet.designated firstArm ∧ Alphabet.designated finalArm ∧
    ¬Alphabet.designated firstArm.flip := by
  unfold Alphabet.designated
  decide +kernel

/- Literal text, odd wrap width and unpadded outer ends. -/
example : pairs P 3 ++ ([H] ++ pairs H 2) = [P,H,P,H,P,H,H,H,P,H,P] := by decide +kernel
example : (pairs H 3).reverse = [P,H,P,H,P,H] := by decide +kernel
example : ((Alphabet.seven 1 (by decide)).visit firstArm).length = 29071 := by
  rw [Alphabet.visit_length]; decide +kernel
example : (hs ((Alphabet.seven 1 (by decide)).visit firstArm)).card = 14536 := by
  rw [Alphabet.visit_h]; decide +kernel
example : (Alphabet.seven 1 (by decide)).assemble 3 [[],[],[]] = [P,P,P,P,P,P] := by
  decide +kernel
example : Seven.limit 1 3 = 972 := by decide +kernel

/- The four distinct visit counts of the six-unit test. -/
open FccHP.Seven in
example : (testWord (bits := 1) (by decide) 0 .donor).length = 42 ∧
    (testWord (bits := 1) (by decide) 0 .outer).length = 54 ∧
    (testWord (bits := 1) (by decide) 0 .borrower).length = 30 ∧
    (testWord (bits := 1) (by decide) 0 .central).length = 18 := by
  decide +kernel
