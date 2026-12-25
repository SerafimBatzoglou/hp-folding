module

public import FccHP.OccurrenceRank

/-! The owner of each normalization position is computed by an endpoint or designated-address lookup. -/
@[expose] public section
namespace FccHP.Occurrence
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def reps (a : Data) := Normalize.reps (edges a) (arity a)
def total (a : Data) := Normalize.count (edges a) (arity a)

def owner (a : Data) (j : ℕ) :=
  let h := edges a * 2
  if j < h then
    if j%2 = 0 then lhs a (j/2) else rhs a (j/2)
  else input a ((j-h)/reps a)

variable (B : System N)

theorem totals : total (encode B) = Normalize.count B.tests N := by
  rw [total,(dimensions B).1,(dimensions B).2.2]

theorem reserved (p : Normalize.Marker B.tests N) :
    owner (encode B) (Normalize.reserved p).val = (B.src.atInput p.1).val := by
  let z := finProdFinEquiv p
  have e : (Normalize.reserved p).val = B.tests*2 + z.val := rfl
  have q : z.val / Normalize.reps B.tests N = p.1.val :=
    congrArg (fun w => w.1.val) (finProdFinEquiv.symm_apply_apply p)
  unfold owner
  simp only [e,reps,(dimensions B).2.2,(dimensions B).1,not_lt.mpr (Nat.le_add_right _ _),
    ↓reduceIte,Nat.add_sub_cancel_left,q,designated]

theorem exact (z : Normalize.Copy B.tests N) :
    owner (encode B) z.val = (Normalize.owner B.src z).val := by
  obtain ⟨x,rfl⟩ := (Normalize.idx B.tests N).surjective z
  rcases x with ⟨i,_|_⟩|p
  · change owner _ (0+2*i.val) = (Normalize.owner B.src (Normalize.head i)).val
    rw [Normalize.head_owner,owner]
    simp only [(dimensions B).2.2,ite_eq_left (by omega : 2*i.val < B.tests*2),zero_add,
      Nat.mul_mod_right,↓reduceIte,Nat.mul_div_cancel_left _ (by decide : 0 < 2),left]
  · change owner _ (1+2*i.val) = (Normalize.owner B.src (Normalize.tail i)).val
    rw [Normalize.tail_owner,owner]
    simp only [(dimensions B).2.2,ite_eq_left (by omega : 1+2*i.val < B.tests*2),
      show (1+2*i.val)%2 = 1 by omega,show (1+2*i.val)/2 = i.val by omega,
      Nat.one_ne_zero,↓reduceIte,right]
  · rw [show Normalize.idx B.tests N (.inr p) = Normalize.reserved p from rfl,
      Normalize.input_owner,reserved]
end FccHP.Occurrence
