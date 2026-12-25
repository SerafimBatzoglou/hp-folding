module
public import TriAPX.SocketTimes

/-! Construct both lists of insert triples and discharge the final
two group clocks against the very same near-to-far positions. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Rail
variable {P : Dimensions} (R : Rail P)

def mark (a : P.anchors.Key) := (R.tick a.1 a.2).toNat + 1

theorem readMark (a : P.anchors.Key) :
    (R.mark a : ℤ) = R.tick a.1 a.2 + 1 ∧
    (R.mark a : ℤ)+4*P.anchors.tag a+6 = R.tick a.1 a.2 + 2*P.stripWidth a.1 a.2 - 1 := by
  have h := (R.bounds (f := a.1) (i := a.2) a.2.isLt).1
  have w : P.stripWidth a.1 a.2 = 2*(P.anchors.tag a : ℤ)+4 := rfl
  unfold mark
  omega

theorem separated (a b : P.anchors.Key)
    (h : R.tick a.1 a.2+2*P.stripWidth a.1 a.2 < R.tick b.1 b.2) :
    R.mark a + 4*P.anchors.tag a + 9 ≤ R.mark b := by
  have := (R.readMark a).2
  have := (R.readMark b).1
  omega

theorem sideOrder (f : Bool) (i j : Fin (P.anchors.n f)) (lt : i < j) :
    R.mark ⟨f,i⟩+4*P.anchors.tag ⟨f,i⟩+9 ≤ R.mark ⟨f,j⟩ :=
  R.separated _ _ (R.ordered (f := f) (i := i) (j := j) lt j.isLt)

theorem apart (a b : P.anchors.Key) (h : a ≠ b) :
    R.mark a+4*P.anchors.tag a+9 ≤ R.mark b ∨
    R.mark b+4*P.anchors.tag b+9 ≤ R.mark a := by
  obtain ⟨f,i⟩ := a
  obtain ⟨g,j⟩ := b
  by_cases eq : f = g
  · subst g
    rcases lt_trichotomy i j with lt|e|gt
    · exact Or.inl (R.sideOrder f i j lt)
    · subst i; contradiction
    exact Or.inr (R.sideOrder f j i gt)
  cases f <;> cases g <;> try contradiction
  · exact (R.across (i := i) (j := j) i.isLt j.isLt).imp (R.separated _ _) (R.separated _ _)
  exact (R.across (i := j) (j := i) j.isLt i.isLt).symm.imp (R.separated _ _) (R.separated _ _)

def triples : Triples P.anchors.Key where
  s := R.finish.toNat
  pos := R.mark
  tag := P.anchors.tag
  positive a := lt_trans (by decide) (P.anchors.palette a).1
  stop a := by
    have := (R.readMark a).2
    have := (R.bounds (f := a.1) (i := a.2) a.2.isLt).2
    omega
  apart := R.apart

def J : P.anchors.Insert where
  data := R.triples
  label _ := rfl
  order f i j h := by
    change R.mark ⟨f,i⟩ < R.mark ⟨f,j⟩
    have := R.sideOrder f i j h
    omega

theorem reading (a : P.anchors.Key) :
    (R.J.data.pos a : ℤ) = R.tick a.1 a.2 + 1 := (R.readMark a).1

theorem floor : P.EndTimes R.J R.cut.toNat := by
  intro f i h
  have t := (P.groupMem.mp h).1
  rw [R.reading]
  change R.tick f i + 1 = _
  rw [R.endEq t,group,Int.toNat_of_nonneg (R.finalRange f).1]

theorem atSocket {t : ℕ} (h : t ≤ P.q) : R.tick (side t) (P.atTurn t) = R.u t := by
  have := P.counts
  have a := P.index (t := t) (j := 0) (by omega) (by unfold copies; split <;> omega)
  simp only [Nat.add_zero] at a
  rcases lt_or_ge (P.atTurn t) (P.stem (side t)) with b|b
  · rw [(R.midEq a.1 b).1,a.2.2.1]
  have e := P.final (side t) b
  split at e
  · omega
  have z : t = P.q := by omega
  have y : side t = false := by unfold side; simp only [decide_eq_false_iff_not]; omega
  have x : P.atTurn t = P.stem (side t) := by omega
  rw [R.endEq b,x,P.groupZero,y,R.left,add_zero,z]
  rfl

theorem first (f : Bool) : R.base < (R.J.data.pos (P.firstTurn f) : ℤ) := by
  rw [R.reading]
  change R.base < R.tick f (P.initial f)+1
  have := R.afterSupply (f := f) le_rfl (P.initialLt f)
  omega

end TriAPX.Patch.Dimensions.Rail
