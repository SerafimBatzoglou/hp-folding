module
public import TriAPX.Roles

/-! Derive incidence sets from the role of each disk and anchor.
A turn belongs to at most two rows even when the level is sparse. -/
@[expose] public section
namespace TriAPX.Formula
open Finset
variable {v n d : ℕ} (F : Formula v n)

def clients (x : F.ColumnId) : Finset (Fin n) :=
  match x.1 with
  | .inl j => F.occurrences j.val
  | .inr j => {j.1}

def users : F.DiskId → Finset (Fin n)
  | .inl x => F.clients x
  | .inr j => {j.1}

theorem clients_bound (h : F.Bounded d) (x : F.ColumnId) : (F.clients x).card ≤ d := by
  unfold clients
  split
  · exact h.2 _
  rw [card_singleton]
  exact h.1

theorem users_bound (h : F.Bounded d) (z : F.DiskId) : (F.users z).card ≤ d := by
  cases z with
  | inl x => exact F.clients_bound h x
  | inr j => rw [users,card_singleton]; exact h.1

structure Rows (n : ℕ) where
  number : RowId n → ℕ
  unique : Function.Injective number

namespace Rows
variable (r : Rows n)

def onTurn (t : ℕ) : Finset (Fin n) :=
  (univ.filter fun i => r.number i = t ∨ r.number i+1 = t).image Prod.fst

theorem incident {i : RowId n} {t : ℕ} (h : r.number i = t ∨ r.number i+1 = t) :
    i.1 ∈ r.onTurn t :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem turn_bound (t : ℕ) : (r.onTurn t).card ≤ 2 := by
  let A := univ.filter fun i => r.number i = t
  let B := univ.filter fun i => r.number i+1 = t
  have a : A.card ≤ 1 := card_le_one.mpr fun i m j n =>
    r.unique ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm)
  have b : B.card ≤ 1 := card_le_one.mpr fun i m j n =>
    r.unique (Nat.add_right_cancel ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm))
  unfold onTurn
  apply card_image_le.trans
  rw [filter_or]
  exact (card_union_le A B).trans (Nat.add_le_add a b)

end Rows
end TriAPX.Formula
