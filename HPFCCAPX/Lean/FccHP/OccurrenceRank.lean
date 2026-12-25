module

public import FccHP.AccessMachine

/-! The number of earlier matching positions is the list index in the formal fiber order. -/
@[expose] public section
namespace FccHP.Occurrence
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

theorem rankOnList (l : List (Fin n)) (j : Fin n)
    (order : l.Pairwise (· < ·)) (mem : j ∈ l) :
    (l.filter (fun i => decide (i.val < j.val))).length = l.idxOf j := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp mem with rfl|h
    · have e : l.filter (fun i => decide (i.val < j.val)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        exact of_decide_eq_true.mt (not_lt.mpr (first i hi).le)
      rw [List.filter_cons_of_neg (by simp),e]
      simp
    have g := first j h
    have v : a.val < j.val := g
    rw [List.filter_cons_of_pos (by exact decide_eq_true v),List.length_cons,ih rest h]
    simp [g.ne]

def prior (name : Fin n → V) (v : V) (k : ℕ) :=
  ∑ i : Fin n, flag (name i = v) * flag (i.val < k)

theorem count (name : Fin n → V) (v : V) (k : ℕ) :
    prior name v k = ((Normalize.copies name v).filter
      (fun i => decide (i.val < k))).length := by
  let l := (Normalize.copies name v).filter (fun i => decide (i.val < k))
  have nd : l.Nodup := (Normalize.copies_unique name v).filter _
  have eq : l.toFinset = Finset.univ.filter (fun i : Fin n => name i = v ∧ i.val < k) := by
    ext i
    simp [l,Normalize.copies_mem]
  change prior name v k = l.length
  rw [← List.toFinset_card_of_nodup nd,eq,Finset.card_filter,prior]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : name i = v <;> simp [flag,h]

theorem width (name : Fin n → V) (v : V) :
    prior name v n = Normalize.width name v := by
  rw [count,List.filter_eq_self.mpr]
  exact fun i _ => decide_eq_true i.isLt

theorem position (name : Fin n → V) (j : Fin n) (v : V) (p : name j = v) :
    prior name v j.val = ((Normalize.number name v).symm ⟨j,p⟩).val := by
  rw [count]
  exact rankOnList _ j ((List.pairwise_lt_finRange _).filter _) ((Normalize.copies_mem name).mpr p)
end FccHP.Occurrence
