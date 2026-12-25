module

public import SquareHP.CentralRow

/-! An occupied-face path cannot cross the cut, because the two sides
    of any central step have different pages. -/
@[expose] public section
namespace SquareHP
namespace Fold
variable {w : Word} (f : Fold w)

def Avoids (T : Set Site) (a b : ℕ) :=
  ∀ t, a ≤ t → t < b → f.sampleFace true t ∈ T → f.sampleFace false t ∉ T

end Fold

namespace Rails.Size.Plan
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {h : Program.Block 10} {j a b : ℕ} {v w : Site}

theorem Cluster.only_page (C : P.Cluster f low h j) (s : Signs) {t : ℕ} {c : Bool}
    (row : P.program.OnRow 12 t) (len : t+1 < P.word.length)
    (u : f.sampleFace c t ∈ (C.cell s).region) : c = C.entryPage s := by
  obtain ⟨r,p,q,x,y,z⟩ := (C.cell s).row_of_read row len u
  change 10+activeBase s ≤ r at p
  change r < 10+activeBase s+2 at q
  have eq : r = entryBand s := by
    unfold activeBase at p q
    unfold entryBand
    split_ifs at * <;> omega
  exact z.symm.trans (congrArg (C.cell s).page eq)

structure SectionArc (P : Plan) (f : Fold P.word) (j : ℕ) (v w : Site) (a b : ℕ)
    : Prop extends P.ReadingArc f j v w a b where
  row : ∀ t, a ≤ t → t < b → P.program.OnRow 12 t

theorem Leg.section_arc (L : P.Leg f low h j) (R : P.Leg f low h (j+1)) (S : P.Scaled)
    (u : Bearing (P.origin f 10 j) (P.origin f 10 (j+1)) v (P.flight 10 j) P.drift)
    (z : Bearing (P.origin f 10 (j+1)) (P.origin f 10 (j+1+1)) w (P.flight 10 (j+1)) P.drift) :
    ∃ a b, P.SectionArc f (j+1) v w a b := by
  obtain ⟨x,y,l,r,A⟩ := L.read_arc R S u z
  refine ⟨x,y,A,fun t g k => ?_⟩
  exact P.between_origins L.first.valid R.last.valid (l.le.trans g) (k.trans r).le

theorem SectionArc.avoids (A : P.SectionArc f j v w a b) (C : P.Cluster f low h j) (s : Signs) :
    f.Avoids (C.cell s).region a b := by
  intro t l r p q
  have e := A.row t l r
  have len : t+1 < P.word.length := lt_of_le_of_lt r A.valid
  have eq := (C.only_page s e len p).trans (C.only_page s e len q).symm
  contradiction

end Rails.Size.Plan
end SquareHP
