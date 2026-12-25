module
public import TriAPX.GateApproach

/-! A list of gates in the supply path. Two comparisons with the
first turns place each disk on the roof side of every ordinary row. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) {I : P.anchors.Insert} {C : P.D.Catalog} (U : I.Disks C)

theorem initialLt (f : Bool) : P.initial f < P.anchors.n f := by
  change P.initial f < P.initial f + P.singles f + P.g
  have := P.counts
  omega

def firstTurn (f : Bool) : P.anchors.Key := ⟨f,⟨P.initial f,P.initialLt f⟩⟩

theorem earlier {x : C.Id} {f : Bool}
    (h : U.first x + (C.text x).s ≤ I.data.pos (P.firstTurn f)) {i : ℕ}
    (lo : P.initial f ≤ i) (hi : i < P.anchors.n f) {j : Idx U.valid.host.word}
    (m : j ∈ block U.valid.host.word ((U.wall f).copy i)) : j < (U.item x).lo := by
  have t : I.data.pos (P.firstTurn f) ≤ I.data.pos ⟨f,⟨i,hi⟩⟩ := by
    rcases lo.eq_or_lt with a|a
    · subst i; exact le_rfl
    exact (I.order f ⟨_,P.initialLt f⟩ ⟨_,hi⟩ a).le
  have := (U.anchors.read hi m).1
  have := (U.clock x).1
  exact Fin.lt_def.mpr (by omega)

def Supply (disk : Fin P.N → C.Id) : Prop :=
  (∀ i, C.radius (disk i).1 (disk i).2 = P.M) ∧
  (∀ i, P.Linked U i (disk i)) ∧
  ∀ i f, U.first (disk i) + (C.text (disk i)).s ≤ I.data.pos (P.firstTurn f)

namespace Supply
variable {P U} {disk : Fin P.N → C.Id} (L : P.Supply U disk) (F : U.FloorData P.n P.M P.m P.T P.q)

def unit (i : Fin P.N) : Column F.plan :=
  P.supplyColumn U F i (disk i) (L.1 i) (L.2.1 i)

theorem separated {i j : Fin P.N} (h : i < j) :
    (L.unit F i).s+40*F.plan.M ≤ (L.unit F j).s := by
  change P.R/2 + P.column i+40*P.M ≤ P.R/2 + P.column j
  have := P.columnGap h
  have := P.room
  omega

theorem precedes (S : Stripe F.plan) (turn : P.N ≤ S.ix) (i : Fin P.N) :
    (L.unit F i).Before S := by
  intro x a y b
  exact max_lt (P.earlier U (L.2.2 i true) turn S.ixLt a)
    (P.earlier U (L.2.2 i false) (Nat.zero_le _) S.iyLt b)

def station (S : Stripe F.plan) (turn : P.N ≤ S.ix) (t : Fin S.n)
    {i j k : Fin P.N} (a : i < j) (b : j < k) : Station S where
  i := t
  L := L.unit F i
  A := L.unit F j
  H := L.unit F k
  preL := L.precedes F S turn i
  preA := L.precedes F S turn j
  preH := L.precedes F S turn k
  left := L.separated F a
  right := L.separated F b

end Supply
end TriAPX.Patch.Dimensions
