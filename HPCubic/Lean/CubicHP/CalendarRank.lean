module

public import CubicHP.SlotFold

/-! Locate a slot by counting strictly earlier keys. Double time and
add the parity bit to break the possible tie on the empty branch. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Bands Finset
noncomputable section

def key (w : Word) (t u : Index) (p : Event) := 2*time w t u p + p.1.toNat

def earlierCount (w : Word) (t u : Index) (p : Event) :=
  ((calendar w t u).map (fun q => if key w t u q < key w t u p then 1 else 0)).sum

theorem empty_line {w : Word} (z : minority w = 0) (t u : Index) (o : Bool) :
    line w t u o = [(o,⟨0,0,false,0⟩)] := by
  have e : row w o (tableFor t u o).2.2 = [] :=
    List.eq_nil_of_length_eq_zero (by rw [Interval.length,z])
  simp [line,dated,Run.order,lists,actions,script,e,Opt.plan,Opt.trace,issue,generate]

theorem key_strict (w : Word) (t u : Index) :
    (calendar w t u).Pairwise (fun p q => key w t u p < key w t u q) := by
  rcases Nat.eq_zero_or_pos (minority w) with z|b
  · rw [calendar,empty_line z,empty_line z,List.cons_merge_cons]
    simp only [compareTime,decide_eq_true_eq]
    split <;> simp [key] <;> omega
  apply (calendar_strict w t u b).imp
  intro p q h
  have v : p.1.toNat ≤ 1 := by cases p.1 <;> decide
  unfold key
  omega

theorem calendar_sum (w : Word) (t u : Index) (f : Event → ℕ) :
    ((calendar w t u).map f).sum =
      ∑ j ∈ range (calendar w t u).length, f (slot (calendar w t u) j) := by
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  have a := congrArg (fun z => (z.map f).sum) (at_all (calendar w t u))
  simp only [List.map_map] at a
  exact a.symm

theorem key_lt (w : Word) (t u : Index) {i j : ℕ} (l : i < j)
    (r : j < (calendar w t u).length) :
    key w t u (slot (calendar w t u) i) < key w t u (slot (calendar w t u) j) := by
  simp only [slot,List.getElem?_eq_getElem (l.trans r),List.getElem?_eq_getElem r,Option.getD_some]
  exact (key_strict w t u).rel_getElem_of_lt (l.trans r) r l

theorem earlier_eq (w : Word) (t u : Index) {j : ℕ} (r : j < (calendar w t u).length) :
    earlierCount w t u (slot (calendar w t u) j) = j := by
  rw [earlierCount,calendar_sum,← sum_filter]
  refine Eq.trans (b := ∑ _i ∈ range j, (1:ℕ))
    (congrArg (fun z : Finset ℕ => ∑ _i ∈ z, (1:ℕ)) ?_) (by simp)
  ext i
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨m,v⟩
    rcases lt_trichotomy i j with l|rfl|l
    · exact l
    · exact False.elim (lt_irrefl _ v)
    exact False.elim (lt_asymm v (key_lt _ _ _ l m))
  exact fun l => ⟨l.trans r,key_lt _ _ _ l r⟩

theorem lookup_sum (w : Word) (t u : Index) (j : ℕ) (f : Event → ℕ) :
    f (slot (calendar w t u) j) =
      if j < (clock w t u).size then
        ((calendar w t u).map fun p => if earlierCount w t u p = j then f p else 0).sum
      else f (false,⟨0,0,false,0⟩) := by
  rw [clock_size]
  split <;> rename_i e
  · rw [calendar_sum]
    symm
    apply Eq.trans (b := ∑ i ∈ range (calendar w t u).length,
      if i = j then f (slot (calendar w t u) i) else 0)
    · exact sum_congr rfl fun i m => by rw [earlier_eq _ _ _ (mem_range.mp m)]
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr e)]
  simp [slot,List.getElem?_eq_none (Nat.le_of_not_lt e)]

end
end CubicHP.Ratio.Frontier.Interval.Edit
