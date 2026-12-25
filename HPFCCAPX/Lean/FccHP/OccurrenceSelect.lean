module

public import FccHP.OccurrenceOwner

/-! Invert a rank by summing only over the unique position having the required owner and rank. -/
@[expose] public section
namespace FccHP.Occurrence
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def seen (a : Data) (x k : ℕ) :=
  ∑ i : Fin (total a), flag (owner a i.val = x) * flag (i.val < k)

def copies (a : Data) (x : ℕ) := seen a x (total a)

def select (a : Data) (x k : ℕ) :=
  ∑ i : Fin (total a), (flag (owner a i.val = x) * flag (seen a x i.val = k)) * i.val

variable (B : System N)

theorem seen_eq (v : Fin B.vars) (k : ℕ) :
    seen (encode B) v.val k = prior (Normalize.owner B.src) v k := by
  rw [seen,totals,prior]
  apply Finset.sum_congr rfl
  intro i _
  rw [Occurrence.exact B i]
  simp only [flag,Fin.val_inj]

theorem copies_eq (v : Fin B.vars) :
    copies (encode B) v.val = Normalize.width (Normalize.owner B.src) v := by
  rw [copies,totals,seen_eq,width]

theorem slot (j : Normalize.Copy B.tests N) (v : Fin B.vars)
    (p : Normalize.owner B.src j = v) :
    seen (encode B) v.val j.val = ((Normalize.number (Normalize.owner B.src) v).symm ⟨j,p⟩).val :=
  (seen_eq B _ _).trans (position _ j _ p)

theorem chosen (v : Fin B.vars) (j : Normalize.Copy B.tests N) (p : Normalize.owner B.src j = v) :
    select (encode B) v.val (seen (encode B) v.val j.val) = j.val := by
  rw [select,totals,Finset.sum_eq_single j]
  · simp [Occurrence.exact B j,p,flag]
  · intro i _ e
    rw [Occurrence.exact B i]
    by_cases h : Normalize.owner B.src i = v
    · have ne : seen (encode B) v.val i.val ≠ seen (encode B) v.val j.val := by
        rw [slot B i v h,slot B j v p]
        intro z
        exact e (congrArg Subtype.val ((Normalize.number (Normalize.owner B.src) v).symm.injective
          (Fin.ext z)))
      simp [flag,ne]
    simp [flag,Fin.val_inj,h]
  · simp

theorem select_eq (v : Fin B.vars) (i : Fin (Normalize.width (Normalize.owner B.src) v)) :
    select (encode B) v.val i.val = (Normalize.index (Normalize.owner B.src) v i).val := by
  let j := Normalize.number (Normalize.owner B.src) v i
  have h := chosen B v j.val j.property
  rw [slot B _ _ j.property,Subtype.coe_eta,Equiv.symm_apply_apply] at h
  exact h
end FccHP.Occurrence
