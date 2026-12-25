module

public import FccHP.ComparePrefix

/-! Compare the visible bit to the endpoint opinion about the selected copy. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

variable (P : Equiv.Perm (X × I)) (R : X → Report I A t)

def answer (x : X) (z : Trial I t) := trip P z.1.val (x,cut z.1 z.2.1)

def opinion (x : X) (z : Trial I t) := vote P R x z.1 (cut z.1 z.2.1)

def error (x : X) (g : A → Table.Bit) (b : Table.Bit) (z : Trial I t) :=
  Table.err (g (opinion P R x z)) b

variable [Fintype I] [DecidableEq A] (M : Menu A)

theorem matching (x : X) (g : A → Table.Bit) (b : Table.Bit)
    (h : g (decode P R M x) ≠ b) (z : Trial I t) :
    matchRate P R M x z.1 z.2.1 ≤ error P R x g b z := by
  unfold matchRate agrees
  split
  · rename_i e
    change opinion P R x z = _ at e
    rw [error,e,show Table.err _ _ = 1 from ite_eq_right h]
  exact Table.err_nonneg _ _

theorem mismatch [Fintype A] [Nonempty I] (pos : 0 < t)
    (x : X) (g : A → Table.Bit) (b : Table.Bit) :
    Table.err (g (decode P R M x)) b ≤ Fintype.card A * avg (error P R x g b) := by
  by_cases e : g (decode P R M x) = b
  · rw [show Table.err _ _ = 0 from ite_eq_left e]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg fun _ _ => Table.err_nonneg _ _)
  rw [show Table.err _ _ = 1 from ite_eq_right e]
  exact (vote_mass P R M pos x).trans
    (mul_le_mul_of_nonneg_left (avg_le (matching P R M x g b e)) (Nat.cast_nonneg _))

end FccHP.Compare
