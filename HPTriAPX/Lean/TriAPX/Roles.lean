module
public import TriAPX.Soundness

/-! Count the physical roles on one level. Variable indices are global,
so the count uses only the variables that occur in these clauses. -/
@[expose] public section
namespace TriAPX
open Finset
variable {v n d : ℕ}

def Clause.vars (c : Clause v) : Finset (Fin v) := {c.first.index,c.second.index,c.third.index}

theorem Clause.vars_bound (c : Clause v) : c.vars.card ≤ 3 := by
  unfold vars
  apply (card_insert_le ..).trans
  have := card_insert_le c.second.index ({c.third.index} : Finset (Fin v))
  rw [card_singleton] at this
  omega

namespace Formula
variable (F : Formula v n)

def live := univ.biUnion fun i => (F i).vars
def occurrences (x : Fin v) := univ.filter fun i => x ∈ (F i).vars
def Bounded (d : ℕ) := 1 ≤ d ∧ ∀ x, (F.occurrences x).card ≤ d

theorem live_bound : F.live.card ≤ 3*n := by
  have t := card_biUnion_le_card_mul univ (fun i => (F i).vars) 3 (fun i _ => (F i).vars_bound)
  rw [card_fin,Nat.mul_comm] at t
  exact t

theorem active {i : Fin n} {x : Fin v} (h : x ∈ (F i).vars) : x ∈ F.live :=
  mem_biUnion.mpr ⟨i,mem_univ i,h⟩

abbrev Advance := Fin 2 × Fin 23
abbrev Test := Fin 3 ⊕ Advance
abbrev RowId (n : ℕ) := Fin n × Option Advance
abbrev Core := (↥F.live) ⊕ (Fin n × Advance)
abbrev ColumnId := F.Core × Fin 3
abbrev DiskId := F.ColumnId ⊕ (Fin n × (Test ⊕ Advance))

theorem row_count (n : ℕ) : Fintype.card (RowId n) = 47*n := by
  simp only [RowId,Advance,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  omega

theorem column_count : Fintype.card F.ColumnId = 3*(F.live.card+46*n) := by
  simp only [ColumnId,Core,Advance,Fintype.card_prod,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
  omega

theorem disk_count : Fintype.card F.DiskId = Fintype.card F.ColumnId + 95*n := by
  unfold DiskId
  rw [Fintype.card_sum,Fintype.card_prod]
  simp only [Test,Advance,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  omega

theorem columns : Fintype.card F.ColumnId ≤ 147*n := by
  rw [F.column_count]
  have := F.live_bound
  omega

theorem disks : Fintype.card F.DiskId ≤ 242*n := by
  rw [F.disk_count]
  have := F.columns
  omega

end Formula
end TriAPX
