module
public import TriAPX.LevelTimes

/-! All clause and check stations are computed from the same list of
gates. The two occurrences of a private gate use identical readouts. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Listing.Times
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} {I : P.anchors.Insert}
    {C : P.D.Catalog} {B : P.Listing F C} {U : I.Disks C}
    {disk : Fin P.N → C.Id} {var : Fin v → Fin P.N}
    (h : B.Times U disk var) (Y : U.FloorData P.n P.M P.m P.T P.q) (G : P.Supply U disk)

def station (i : Fin n) (t : Test) :=
  (h.row i).station Y G (B.atTest i t) (B.triple (F.center i t)).1 (B.triple (F.center i t)).2

def verify (i : Fin n) (t : Advance) : ShortCheck (h.station Y G i (.inr t)) :=
  (h.short i t).check Y G (B.triple (.inr (i,t))).1 (B.triple (.inr (i,t))).2 _
    rfl (B.toPart.brief i t) (h.check i t)

theorem literal (i : Fin n) (a : Fin 3) :
    (h.station Y G i (.inl a)).LiteralAt (varTable U disk var) ((F i).atLit a)
      (200000*(a.val : ℤ)*P.M) := by
  have e : var ((F i).atLit a).index = B.pos (F.center i (.inl a),1) :=
    h.variableAt (F.rootVar i a)
  constructor
  · change U.item (disk (var ((F i).atLit a).index)) =
      U.item (disk (B.pos (F.center i (.inl a),1)))
    rw [e]
  · change P.axis (var ((F i).atLit a).index) = P.axis (B.pos (F.center i (.inl a),1))
    rw [e]
  exact (h.row i).literal Y G (B.triple (F.center i (.inl a))).1 (B.triple (F.center i (.inl a))).2
    a _ (h.due i (.inl a))

theorem advance (i : Fin n) (b : Fin 2) (j : Fin 23) :
    (h.station Y G i (.inr (b,j))).Due (200000*(b.val : ℤ)*P.M + advanceTime P.M j.val) :=
  (h.row i).advance Y G (B.triple (.inr (i,b,j))).1 (B.triple (.inr (i,b,j))).2
    b j (h.due i (.inr (b,j)))

theorem ahead {i : Fin n} {a b : Test} (lt : F.key (F.center i a) < F.key (F.center i b)) :
    (h.station Y G i a).Ahead (h.station Y G i b) :=
  G.separated Y (B.ordered lt 2 1)

end TriAPX.Patch.Dimensions.Listing.Times
