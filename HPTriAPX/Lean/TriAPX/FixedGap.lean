module
public import TriAPX.PlaceScan

/-! The physical construction is a polynomial-time binary word map
from a sorted formula and a programmable inventory. At the fixed
decision gap the entire map from any NP language is unconditional. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

def startAddr (A : Single) (d : A.C.Id) : Fin (A.rail.finish.toNat+1) :=
  ⟨(A.first d).toNat,Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (A.U.fits d))⟩

namespace Drawing
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
  (h : Drawing k x A)
include h

theorem placement (d : ∀ u, (A u).C.Id) (idx : Count k x (fun u => (d u).2.val)) :
    Signed k x (fun u => (A u).first (d u)) ∧
    Check k x (fun u => (A u).facing (d u) = true) := by
  have s : Count k x (fun u => ((A u).first (d u)).toNat) := by
    apply Count.locate (fun u => Numbering.fin ((A u).rail.finish.toNat+1))
      (fun u => startAddr (A u) (d u)) h.inventory.rail.finish.pos.succ
    intro W f z j src t
    have q := (h.pull src).query (fun w => d (f w)) (Pins.count_from idx src)
      (fun w a _ => (j w).val = a.toNat)
      (fun _ _ _ _ _ p c _ => Check.eq (Pins.count_from t p) c.pos)
    exact q.bit fun _ => decide_eq_true_iff.trans Fin.ext_iff
  refine ⟨(Signed.nat s).congr (fun u => (A u).installed.read (A u).facing (d u)),?_⟩
  exact h.query d idx (fun _ _ b => b = true)
    (fun _ _ _ _ b _ _ t => ⟨b,t,fun _ => Iff.rfl⟩)

theorem clock : Clock k x A :=
  assembleClock (A := A) h.inventory.rail h.inventory.catalog
    (fun _ _ _ j src idx => (h.pull src).placement j idx)

theorem write : Fast k x (fun u => binary (Binary.bits (A u).word)) :=
  h.clock.write

end Drawing

theorem decisionDrawing : Drawing (fun _ => ()) Decision.Input.tape single :=
  ⟨decisionInventory,fromTape⟩

theorem decisionWord : Poly Decision.Input.tape (binary ∘ Binary.bits) Decision.Input.word :=
  decisionDrawing.clock.poly

end TriAPX.Program

/-- A fixed contact gap for unrestricted folds of binary words on
the two-dimensional triangular lattice. The reduction writes the word
in polynomial time on the TM0 model, with one bit per letter. -/
theorem TriAPX.Decision.fixedGap : TriAPX.Decision.FixedGapHard :=
  TriAPX.Decision.of_word_time TriAPX.Program.decisionWord
