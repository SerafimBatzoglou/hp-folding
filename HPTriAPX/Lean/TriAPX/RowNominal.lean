module
public import TriAPX.SupplyList

/-! Nominal time in the left-to-right reading of a row. In reverse
backbone order the prefix of disks is a suffix of the index set. -/
@[expose] public section
namespace TriAPX.RowClock
open Finset
variable {n : ℕ} {w : Word} (item : Fin n → LocalUnit w)

def saving (width : ℤ) (i : Fin n) :=
  ((item i).hi.val : ℤ) - (item i).lo.val - width
def first (forward : Bool) (i : Fin n) := if forward then (item i).lo else (item i).hi
def prior (forward : Bool) (i : Fin n) :=
  univ.filter fun j => if forward then j < i else i < j

theorem span (i : Fin n) : (item i).lo < (item i).hi := by
  have v := (item i).span 0
  exact Fin.lt_def.mpr (v.1.trans_lt (((item i).pair 0).order.trans_le v.2))

variable {a b : Idx w} (inside : ∀ i, min a b ≤ (item i).lo ∧ (item i).hi ≤ max a b)
include inside

theorem total (width : ℤ) :
    nominalTime item width a b = |(b.val : ℤ)-a.val| - ∑ i, saving item width i := by
  have h : univ.filter (fun i => min a b ≤ (item i).lo ∧ (item i).hi ≤ max a b) = univ :=
    filter_true_of_mem (fun i _ => inside i)
  rw [nominalTime,h]
  rfl

variable (order : ∀ i j, i < j → (item i).hi < (item j).lo)
include order

theorem crossing (i j : Fin n) :
    (min a (first item (decide (a < b)) i) ≤ (item j).lo ∧
      (item j).hi ≤ max a (first item (decide (a < b)) i)) ↔
    (if decide (a < b) then j < i else i < j) := by
  have hi := inside i
  have hj := inside j
  have u := span item i
  have v := span item j
  by_cases f : a < b
  · rw [min_eq_left f.le,max_eq_right f.le] at hi hj
    simp only [first,decide_eq_true f,ite_true,min_eq_left hi.1,max_eq_right hi.1,
      hj.1,true_and]
    refine ⟨fun h => ?_,fun h => (order j i h).le⟩
    rcases lt_trichotomy j i with l|rfl|r
    · exact l
    · exact (u.not_ge h).elim
    exact ((v.trans_le h).not_ge ((u.trans (order _ _ r)).le)).elim
  rw [min_eq_right (le_of_not_gt f),max_eq_left (le_of_not_gt f)] at hi hj
  simp only [first,decide_eq_false f,Bool.false_eq_true,ite_false,min_eq_right hi.2,
    max_eq_left hi.2,hj.2,and_true]
  refine ⟨fun h => ?_,fun h => (order i j h).le⟩
  rcases lt_trichotomy i j with l|rfl|r
  · exact l
  · exact (u.not_ge h).elim
  exact ((u.trans_le h).not_ge ((v.trans (order _ _ r)).le)).elim

theorem entry (width : ℤ) (i : Fin n) :
    nominalTime item width a (first item (decide (a < b)) i) =
    |((first item (decide (a < b)) i).val : ℤ)-a.val| -
      ∑ j ∈ prior (decide (a < b)) i, saving item width j := by
  unfold nominalTime prior saving
  congr 1
  exact sum_congr (filter_congr (fun j _ => crossing item inside order i j)) (by intros; rfl)

end TriAPX.RowClock
