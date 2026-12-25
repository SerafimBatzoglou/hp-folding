module
public import Ratio.Prices
public import Ratio.Mobile

/-! Soundness of a columnwise certificate for the all-length recurrence.
A missing entry has code zero. Otherwise the code is the signed value
plus 174. The separation from zero prevents crediting a missing child. -/
@[expose] public section
namespace Ratio.Lanes
open Pack

def decode (a : ℕ) : Option ℤ := if a = 0 then none else some ((a : ℤ)-174)

structure Matrix where
  W : Wiring
  size : ℕ
  column : Row
  offers : ℕ → Flag → List ℕ

def credited (w : ℕ) := Offer.credit (book.data w)
def target (w : ℕ) := Offer.dst (book.data w)

def matchesEdge (i : ℕ) (k : Flag) (w : ℕ) : Bool :=
  decide (w < book.count) && Nat.beq (Offer.src (book.data w)) i &&
  decide (kind (Offer.tag (book.data w)) = k) && decide (credited w ≤ 6)

theorem matchesEdge_ok {i k w} (h : matchesEdge i k w) :
    mobile.edge i k (target w) (credited w) ∧ credited w ≤ 6 := by
  simp only [matchesEdge,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at h
  exact ⟨⟨w,h.1.1.1,h.1.1.2,h.1.2,rfl,rfl⟩,h.2⟩

namespace Matrix
variable (D : Matrix)

def read (i : ℕ) := if i < D.size then D.column i else 0

def entry (x : Fin D.W.size) (i : ℕ) := decode (get (D.read i) x.val)

def emptyOK (i : ℕ) : Bool :=
  let a := get (D.read i) 0
  Nat.beq a 0 || (Nat.beq (field (stateData i) 3 1) 1 && decide (a ≤ 174))

def reward (w : ℕ) := D.read (target w) + fill D.W.size (14*credited w)

def payments (t : ℕ) : List ℕ → ℕ
  | [] => meets D.W.size (fill D.W.size 20) t
  | w::ws => meets D.W.size (D.reward w) t ||| payments t ws

def pays (i : ℕ) (k : Flag) : Bool :=
  (D.offers i k).all (matchesEdge i k) &&
    every D.W.size (D.payments (D.W.due (D.read i) k) (D.offers i k))

def test (i : ℕ) := proper D.W.size (D.read i) && D.emptyOK i &&
    D.pays i .zero && D.pays i .short && D.pays i .long

structure Checked : Prop where
  wiring : D.W.Valid
  checks : Pack.Valid D.test id D.size
  initial : every D.W.size (meets D.W.size (D.read 0) (fill D.W.size 131))

variable {D}

theorem Checked.inside (h : D.Checked) {i : ℕ} (hi : i < D.size) :
    proper D.W.size (D.read i) ∧ D.emptyOK i ∧ ∀ k, D.pays i k := by
  have v : D.test i := h.checks i hi
  simp only [test,Bool.and_eq_true] at v
  exact ⟨v.1.1.1.1,v.1.1.1.2,by rintro (_|_|_);exact v.1.1.2;exact v.1.2;exact v.2⟩

theorem Checked.present {x : Fin D.W.size} {i : ℕ} {z : ℤ} (e : D.entry x i = some z) :
    i < D.size ∧ get (D.read i) x.val ≠ 0 ∧ z = (get (D.read i) x.val : ℤ) - 174 := by
  unfold entry decode at e
  split at e
  · contradiction
  next hn =>
    refine ⟨?_,hn,(Option.some.inj e).symm⟩
    by_contra h
    simp [read,h,get] at hn

theorem Checked.bounded (h : D.Checked) (i : ℕ) : Bounded D.W.size (D.read i) 255 := by
  by_cases b : i < D.size
  · exact proper_bound (h.inside b).1
  rw [read,ite_eq_right b]
  exact zero_bound _ _

def Checked.profiles (h : D.Checked) : Profiles mobile (Fin D.W.size) where
  base := h.wiring.baseIx
  extend := h.wiring.next
  positive := D.W.pos
  value := D.entry
  emptyTag := h.wiring.start
  stepTag := h.wiring.label
  empty := by
    intro i z e
    obtain ⟨hi,ne,rfl⟩ := Checked.present e
    have a := (h.inside hi).2.1
    change get (D.read i) 0 ≠ 0 at ne
    simp only [emptyOK,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,decide_eq_true_eq,
      ne,false_or] at a
    exact ⟨a.1,by change (get (D.read i) 0 : ℤ)-174 ≤ 0; omega⟩

end Matrix
end Ratio.Lanes
