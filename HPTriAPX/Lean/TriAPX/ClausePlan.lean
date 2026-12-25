module
public import TriAPX.CommonGate

/-! Assembly of all 49 tests and their 46 short checks on the same
unrestricted folding and with the same readout for every variable. -/
@[expose] public section
namespace TriAPX
variable {w : Word} {P : Plan w} {v : ℕ} {X : Variables w v} {l : Literal v} {c : Clause v}
    {f : Fold w} {D : RoofData f} {C : Chord D.pair} {S : Stripe P} {N : Needs w} {p : ℤ}

structure Station.LiteralAt (T : Station S) (X : Variables w v) (l : Literal v) (p : ℤ) : Prop where
  unit : X.unit l.index = T.A.disk
  column : X.column l.index = T.A.s
  due : T.Due (literalTime P.M p l.positive)

theorem Station.LiteralAt.realize {T : Station S} (h : T.LiteralAt X l p)
    (a : S.Active (D := D) C) (ok : N.Met P f) (used : T.Uses N)
    (phase : 0 ≤ p ∧ p ≤ 400000*P.M) :
    ∃ V : Trial a.journey.row, T.Observed D V (literalTime P.M p l.positive) ∧
      V.represents l (X.read P.cap D P.E P.R P.M) p := by
  have bound : -500000*P.M ≤ literalTime P.M p l.positive ∧
      literalTime P.M p l.positive ≤ 500000*P.M := by
    have := P.positive
    unfold literalTime
    split <;> omega
  obtain ⟨V,b⟩ := T.observe a ok used bound h.due
  refine ⟨V,b,?_,b.schedule⟩
  rw [Variables.read,h.unit,h.column]
  exact b.reading

structure ClausePlan (P : Plan w) (X : Variables w v) (c : Clause v) where
  row : Stripe P
  A : Station row
  B : Station row
  Z : Station row
  first : A.LiteralAt X c.first 0
  second : B.LiteralAt X c.second (200000*P.M)
  third : Z.LiteralAt X c.third (400000*P.M)
  ab : Run A B 0
  bz : Run B Z (200000*P.M)

namespace ClausePlan
variable (H : ClausePlan P X c)

structure Uses (N : Needs w) : Prop where
  row : H.row.Uses N
  first : H.A.Uses N
  second : H.B.Uses N
  third : H.Z.Uses N
  ab : H.ab.Uses N
  bz : H.bz.Uses N

theorem realize (h : P.Scene D) (ok : N.Met P f) (used : H.Uses N) :
    Nonempty (ClauseRow P.M P.m (X.read P.cap D P.E P.R P.M) c) := by
  have := P.positive
  obtain ⟨_,a⟩ := H.row.activate h (used.row.intact ok)
  obtain ⟨A,fA,rA⟩ := H.first.realize a ok used.first (by omega)
  obtain ⟨B,fB,rB⟩ := H.second.realize a ok used.second (by omega)
  obtain ⟨Z,fZ,rZ⟩ := H.third.realize a ok used.third (by omega)
  obtain ⟨ab⟩ := H.ab.bridge a ok used.ab (by omega) fA fB
  obtain ⟨bz⟩ := H.bz.bridge a ok used.bz (by omega) fB fZ
  exact ⟨⟨a.journey.row,A,B,Z,fA.lead,rA,rB,rZ,ab,bz⟩⟩

end ClausePlan
end TriAPX
