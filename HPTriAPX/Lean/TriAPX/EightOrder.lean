module
public import TriAPX.EightClock

/-! A, B, C, D indexing for an arbitrary occurrence of a local unit.
The crossing calculations use the order in the host word. -/
@[expose] public section
namespace TriAPX.Slots
namespace Eight

/-- Physical visit number of the early (false) or late (true) endpoint
of a pair in the host word. Pair numbers 0 through 3 denote A through D. -/
def visit (rev : Bool) (j : Fin 4) (late : Bool) : Fin (8*1) :=
  if rev = late then ![1,4,0,2] j else ![7,6,3,5] j

def rank (rev : Bool) (i : Fin (8*1)) : ℕ :=
  if rev then 7-i.val else i.val

theorem twin : ∀ rev j,
    (owner (visit rev j false)).1 = (owner (visit rev j true)).1 ∧
    rank rev (visit rev j false) < rank rev (visit rev j true) := by decide +kernel

theorem within : ∀ rev,
    rank rev (visit rev 0 false) < rank rev (visit rev 1 false) ∧
    rank rev (visit rev 1 true) < rank rev (visit rev 0 true) := by decide +kernel

def interleaves (rev : Bool) (i j : Fin 4) : Prop :=
  Alternates (rank rev) (visit rev i false,visit rev i true) (visit rev j false,visit rev j true)

theorem chain : ∀ rev, (interleaves rev 0 2 ∨ interleaves rev 2 0) ∧
    (interleaves rev 2 3 ∨ interleaves rev 3 2) ∧
    (interleaves rev 3 1 ∨ interleaves rev 1 3) := by
  unfold interleaves Alternates
  decide +kernel

end Eight
namespace Outer
open Eight
variable {T : ℤ} {α : Type} [Fintype α] {B : Triples α}
  (A : Outer 1 T) (I : A.slideText.Insert B)

theorem rank_order {i j : Fin (8*1)} (h : rank I.rev i < rank I.rev j) :
    (I.mark (owner i)).val < (I.mark (owner j)).val := by
  unfold rank at h
  cases e : I.rev
  · simp only [e,Bool.false_eq_true,ite_false] at h
    have t := A.read_order I (i := i) (j := j) h
    simp only [Triples.Insert.read,e,Bool.false_eq_true,ite_false] at t
    omega
  simp only [e,ite_true] at h
  have t := A.read_order I (i := j) (j := i) (by omega)
  simp only [Triples.Insert.read,e,ite_true] at t
  omega

def localPair (j : Fin 4) : LocalPair B.word where
  u := I.mark (owner (visit I.rev j false))
  v := I.mark (owner (visit I.rev j true))
  left := I.marker _
  right := I.marker _
  order := A.rank_order I (twin I.rev j).2
  label := by
    rw [I.size,I.size]
    change 2*A.rack.markSize _ + 1 = 2*A.rack.markSize _ + 1
    rw [(twin I.rev j).1]

theorem weave {i j : Fin 4} (h : interleaves I.rev i j) :
    (A.localPair I i).straddles (A.localPair I j) :=
  ⟨A.rank_order I h.1,A.rank_order I h.2.1,A.rank_order I h.2.2⟩

theorem alternating {i j : Fin 4} (h : interleaves I.rev i j ∨ interleaves I.rev j i) :
    (A.localPair I i).crosses (A.localPair I j) :=
  h.imp (A.weave I) (A.weave I)

def item : LocalUnit B.word where
  lo := I.lo
  hi := I.hi
  pair := A.localPair I
  span _ := ⟨(I.span _).1,(I.span _).2⟩
  before := A.rank_order I (within I.rev).1
  after := A.rank_order I (within I.rev).2
  ac := A.alternating I (chain I.rev).1
  cd := A.alternating I (chain I.rev).2.1
  db := A.alternating I (chain I.rev).2.2

end Outer
end TriAPX.Slots
