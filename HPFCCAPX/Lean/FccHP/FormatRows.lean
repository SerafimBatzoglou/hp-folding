module

public import FccHP.FormatFields

/-! Finite arrays, wire references, truth tables and directions. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

def empty (X : Type) : Field (Fin 0 → X) where
  write _ := []
  read xs := some (Fin.elim0,xs)
  law f _ := by have h : (Fin.elim0 : Fin 0 → X) = f := Subsingleton.elim _ _; simp [h]

def rows (A : Field X) : (k : ℕ) → Field (Fin k → X)
  | 0 => empty X
  | k+1 => (A.prod (rows A k)).equiv (Fin.consEquiv (fun _ : Fin (k+1) => X)).symm

theorem length_rows (A : Field X) (b : ℕ) (h : ∀ x, (A.write x).length ≤ b)
    (k : ℕ) (x : Fin k → X) : ((rows A k).write x).length ≤ k*b := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change (A.write (x 0) ++ (rows A k).write (fun i => x i.succ)).length ≤ (k+1)*b
    rw [List.length_append,Nat.succ_mul,add_comm (k*b)]
    exact Nat.add_le_add (h _) (ih _)

def finite (k : ℕ) : Field (Fin k) :=
  unary.via Fin.val (fun x => if h : x < k then some ⟨x,h⟩ else none)
    (by intro i; simp)

def wire (t n : ℕ) : Field (Wire t n) := (finite (t+n)).equiv finSumFinEquiv

theorem length_wire (x : Wire t n) : ((wire t n).write x).length ≤ t+n := by
  change (unary.write (finSumFinEquiv x).val).length ≤ t+n
  rw [length_nat]
  exact (finSumFinEquiv x).isLt

def onBool (A : Field X) : Field (Bool → X) :=
  (A.prod A).equiv (Equiv.boolArrowEquivProd X)

def truth := onBool (onBool bit)

theorem length_truth (x : Bool → Bool → Bool) : (truth.write x).length = 4 := rfl

def sense := bit.equiv (Y := Mode) {
  toFun := fun | .maximize => true | .minimize => false
  invFun := fun | true => .maximize | false => .minimize
  left_inv := by intro d; cases d <;> rfl
  right_inv := by intro d; cases d <;> rfl
}

end FccHP.Format
