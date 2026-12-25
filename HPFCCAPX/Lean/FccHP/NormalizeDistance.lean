module

public import FccHP.NormalizeCosts

/-! Normalized bit distances and the effect of rounding the dedicated copies. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable (S : Source V A m N)

abbrev Word (N : ℕ) := Fin N → Table.Bit

def bits (a : V → A) : Word N := fun j => S.read j (a (S.atInput j))

def seen (u : Copy m N → A) (k : Marker m N) := S.read k.1 (u (reserved k))

def diff [Fintype I] (f g : I → Table.Bit) := avg (fun i => Table.err (f i) (g i))

theorem diff_nonneg [Fintype I] (f g : I → Table.Bit) : 0 ≤ diff f g :=
  Finset.expect_nonneg (fun _ _ => Table.err_nonneg _ _)

theorem triangle [Fintype I] (f g h : I → Table.Bit) :
    diff f h ≤ diff f g + diff g h := by
  unfold diff
  rw [← avg_add]
  exact avg_le fun _ => Table.err_triangle _ _ _

theorem diff_fraction [Fintype I] (f g : I → Table.Bit) :
    diff f g = ((Finset.univ.filter (fun i => f i ≠ g i)).card : ℚ) / Fintype.card I := by
  rw [diff,avg,Fintype.expect_eq_sum_div_card,← Finset.sum_boole]
  simp [Table.err]

def repeatBits (m : ℕ) (f : Word N) (k : Marker m N) := f k.1

theorem repeat_diff (m : ℕ) (f g : Word N) :
    diff (repeatBits m f) (repeatBits m g) = diff f g := by
  let : NeZero (reps m N) := ⟨Nat.succ_ne_zero _⟩
  rw [diff,avg_prod]
  simp only [repeatBits,avg_const]; rfl

variable [DecidableEq V] [DecidableEq A] (M : Menu A) (u : Copy m N → A)

theorem seen_cost :
    (Finset.univ.filter (fun k => repeatBits m (bits S (project S M u)) k ≠ seen S u k)).card ≤
      (edits (owner S) M u).card := by
  refine Finset.card_le_card_of_injOn reserved ?_ reserved_inj.injOn
  intro k h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun t => ?_⟩
  rw [input_owner] at t
  apply (Finset.mem_filter.mp h).2
  unfold repeatBits bits seen
  rw [t]; rfl

end FccHP.Normalize
