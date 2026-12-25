module

public import SquareHP.TripleReadout

/-! Loss arithmetic at the interface between two verified parts.
    Frames, SmallPieces and Placement are still geometric obligations. -/
@[expose] public section
namespace SquareHP
namespace Strip
open Frames Occupancy

variable {ι : Type} [DecidableEq ι] {I D F T C : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
  {p : ι → ℕ → Site} {v : ι → Site} {Q Z e a : ℤ}
  {S : ι → Section} {width : ι → ℤ} {q : ℕ} {triple : ι → Finset ι} {home : ι → ι}

def absent (F T C D : Finset ι) (S : ι → Section) (a : ℤ) :=
  D ∪ free (T ∪ C) F D S a

def readout (F T C D : Finset ι) (S : ι → Section) (a : ℤ) (home : ι → ι) :=
  full F (T \ absent F T C D S a) home

theorem recovery (G : Packing I D n r p v Q Z e)
    (H : Frames F I D S width n r p Q Z e) (B : SmallPieces (T ∪ C) I D S n r p Q Z e)
    (sep : Disjoint T C) (tokens : T.card = 3*q) (covers : C.card+q = F.card)
    (pos : 0 ≤ e) (small : 7*e < 2*Z) (large : 120*e < a)
    (trim : 2*e+2*a*F.card ≤ Z) (length : 0 ≤ Q)
    (placed : Placement F (T \ absent F T C D S a) (C \ absent F T C D S a) triple home) :
    Matching F triple (readout F T C D S a home) ∧
      q ≤ (readout F T C D S a home).card + 338 + 60*D.card :=
  ⟨placed.matching,loss sep tokens covers placed.assigned
    (free_count H G B pos small large trim length)⟩

end Strip

namespace Rails.Size.Plan
open Strip Strip.Frames Strip.Occupancy

theorem high_loss (P : Plan) (f : Fold P.word)
    (h : ¬672*(P.size.ceiling-f.score) < P.size.mobile) :
    P.size.q ≤ 8000*(P.size.ceiling-f.score) := by
  have := P.size.enough
  unfold mobile groups at h
  omega

variable {ι : Type} [DecidableEq ι] {I F T C : Finset ι} {start len : ι → ℕ}
  {P : Plan} {f : Fold P.word} {S : ι → Section} {width : ι → ℤ}
  {triple : ι → Finset ι} {home : ι → ι} {a : ℤ}

theorem Printed.recovery (R : P.Printed I start len)
    (low : 672*(P.size.ceiling-f.score) < P.size.mobile)
    (U : P.Scaled) (V : P.FrameBound) (W : P.LargeRadii)
    (H : Frames F I (P.missing I start len f low) S width len (P.pieceRadius start)
      (P.position start f) P.QZ P.Z P.tolerance)
    (B : SmallPieces (T ∪ C) I (P.missing I start len f low) S len (P.pieceRadius start)
      (P.position start f) P.QZ P.Z P.tolerance)
    (sep : Disjoint T C) (tokens : T.card = 3*P.size.q) (covers : C.card+P.size.q = F.card)
    (large : 120*P.tolerance < a) (trim : 2*P.tolerance+2*a*F.card ≤ P.Z)
    (placed : Placement F
      (T \ absent F T C (P.missing I start len f low) S a)
      (C \ absent F T C (P.missing I start len f low) S a) triple home) :
    Matching F triple (readout F T C (P.missing I start len f low) S a home) ∧
      P.size.q ≤ (readout F T C (P.missing I start len f low) S a home).card +
        8000*(P.size.ceiling-f.score) + 4001738 := by
  obtain ⟨e,_,count,G⟩ := R.extract low U V W
  have u := P.coarse U V
  have small : 7*P.tolerance < 2*(P.Z:ℤ) := by unfold tolerance at e ⊢; omega
  have size : 0 ≤ P.QZ := by unfold QZ; omega
  obtain ⟨m,k⟩ := Strip.recovery G H B sep tokens covers e.le small large trim size placed
  exact ⟨m,by omega⟩

end Rails.Size.Plan
end SquareHP
