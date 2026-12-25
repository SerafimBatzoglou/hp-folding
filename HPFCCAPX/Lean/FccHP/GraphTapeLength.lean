module

public import FccHP.GraphTapeFields

/-! Bit bounds including all unary addresses and all 256 predicate bits per test. -/
@[expose] public section
namespace FccHP.GraphTape
open Iterate Materialize NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ}

open Format (length_nat length_rows)

theorem finite_le (z : Fin v) : ((finite v).write z).length ≤ v := by
  change (unary.write z.val).length ≤ v
  rw [length_nat]
  exact z.isLt

theorem bits (n : ℕ) (f : Fin n → Table.Bit) : ((rows bit n).write f).length ≤ n :=
  (length_rows bit 1 (fun _ => le_rfl) n f).trans (by simp)

theorem cost (a : Body N v m) :
    ((body N v m).write a).length ≤ m*v + (m*v + (m*256 + (N*v + N*16))) := by
  unfold body
  simp only [Format.Field.prod,List.length_append]
  apply Nat.add_le_add (length_rows _ _ finite_le _ _)
  apply Nat.add_le_add (length_rows _ _ finite_le _ _)
  apply Nat.add_le_add (length_rows _ 256 (bits _) _ _)
  exact Nat.add_le_add (length_rows _ _ finite_le _ _) (length_rows _ 16 (bits _) _ _)

theorem header (B : System N) : B.size ≤ (encode B).length := by
  simp only [encode,System.size,List.length_append,length_nat]
  omega

theorem length (B : System N) (p : N ≤ B.tests) :
    (encode B).length ≤ 3*B.size*B.size + 275*B.size + 3 := by
  have h := cost (fields B)
  have v : B.vars ≤ B.size := Nat.le_add_right _ _
  have m : B.tests ≤ B.size := Nat.le_add_left _ _
  have w := Nat.mul_le_mul m v
  have r := Nat.mul_le_mul (p.trans m) v
  simp only [encode,List.length_append,length_nat]
  rw [Nat.mul_assoc]
  omega
end FccHP.GraphTape
