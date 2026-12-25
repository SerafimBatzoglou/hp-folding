module

public import FccHP.TableSchedule

/-! Partition into three internal rows and one row linking the tables. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

variable {B : Type} [Fintype B] [DecidableEq B] {V : Type}

namespace Locations
variable (l : Locations A B V) (R : A × B → Bit) (read : V → Bit)

theorem left_row : l.row R read 0 = total (read ∘ l.left)/3 := by
  rw [← internal_mean]
  simp only [row,block,avg_prod,avg_const]

theorem right_row : l.row R read 1 = total (read ∘ l.right)/3 := by
  rw [← internal_mean]
  simp only [row,block,avg_prod,avg_const]

theorem aux_row : l.row R read 2 = total (read ∘ l.aux)/3 := by
  rw [← internal_mean]
  simp only [row,block,avg_prod,avg_const]

theorem bridge_row : l.row R read 3 =
    (projection Prod.fst (read ∘ l.aux) (read ∘ l.left) +
     projection Prod.snd (read ∘ l.aux) (read ∘ l.right) + shift (read ∘ l.aux) R 1)/3 := by
  rw [← cross_mean,← cross_mean,← member_mean,row,three]
  simp only [block,bridge,avg_prod,avg_const]

theorem exact_loss : avg (fun k => miss (l.query R k) read) =
    rate R (read ∘ l.left) (read ∘ l.right) (read ∘ l.aux) := by
  rw [blocks,left_row,right_row,aux_row,bridge_row,rate]
  ring

end Locations

end FccHP.Table
