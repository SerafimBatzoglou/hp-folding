module
public import Ratio.Tally

/-! An offer must carry a geometric witness from every source variant.
The destination variant can depend on the source. -/
@[expose] public section
namespace Ratio.Pack
open HMask

structure Tables where
  states : Row
  space : Row
  pay : Row
  size : ℕ
  nSpace : ℕ
  nPay : ℕ

def variants (s : ℕ) := field s 0 3
def terminal (s : ℕ) := field s 3 1 = 1
def occ (s i : ℕ) := field s (4+i*65) 17
def hs (s i : ℕ) := field s (21+i*65) 48
def view (s i : ℕ) := terrain (occ s i) (known (hs s i))

namespace Offer

def src (z : ℕ) := field z 0 13
def dst (z : ℕ) := field z 13 13
def tag (z : ℕ) := field z 26 2
def credit (z : ℕ) := field z 28 3
def sp (z i : ℕ) := field z (31+i*33) 14
def pa (z i : ℕ) := field z (45+i*33) 16
def toAlt (z i : ℕ) := field z (61+i*33) 3

def agrees (s t z i b p : ℕ) : Bool :=
  let j := toAlt z i
  decide (j < variants t) &&
  Nat.beq (Space.src b) (occ s i) && Nat.beq (Space.dst b) (occ t j) &&
  Nat.beq (Pay.src p) (hs s i) && Nat.beq (Pay.dst p) (hs t j) &&
  Nat.beq (Space.tag b) (tag z) && Nat.beq (Space.disp b) (Pay.disp p) &&
  Nat.beq (Pay.value p) (credit z + debit (kind (tag z)))

end Offer
namespace Tables
open Offer
variable (T : Tables)

def witness (z i : ℕ) : Bool :=
  decide (sp z i < T.nSpace) && decide (pa z i < T.nPay) &&
  agrees (T.states (src z)) (T.states (dst z)) z i (T.space (sp z i)) (T.pay (pa z i))

def test (z : ℕ) : Bool :=
  decide (dst z < T.size) &&
    (List.range (variants (T.states (src z)))).all (T.witness z)

structure Checked : Prop where
  spatial : Valid Space.test T.space T.nSpace
  points : Valid Pay.test T.pay T.nPay

theorem Checked.step {T : Tables} (h : T.Checked) {z i : ℕ} (ok : T.witness z i) :
    let s := T.states (src z)
    let t := T.states (dst z)
    let j := toAlt z i
    j < variants t ∧ ∃ m, (view s i).frame.Step (view t j).frame (kind (Offer.tag z)) m (credit z) := by
  simp only [witness,agrees,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at ok
  obtain ⟨⟨u,v⟩,⟨⟨⟨⟨⟨⟨⟨bound,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩⟩ := ok
  have safe := h.spatial _ u
  obtain ⟨old,pay⟩ := Pay.sound (h.points _ v)
  rw [c,d,← f] at old
  rw [c,← f,g,← e] at pay
  have step := Space.safe safe _ _ old _ pay
  rw [a,b,e] at step
  exact ⟨bound,_,step⟩

end Tables
end Ratio.Pack
