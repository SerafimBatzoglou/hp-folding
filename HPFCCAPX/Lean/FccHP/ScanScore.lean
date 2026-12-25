module

public import FccHP.ScanValidity

/-! Row and column counts for every nonconsecutive unordered HH pair. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data} {i j k : ℕ}

def mark (u a : Data) (i j : ℕ) :=
  cell u i = 1 ∧ cell u j = 1 ∧ i+1 < j ∧ close (counts a i (j-i))

instance (u a : Data) (i j : ℕ) : Decidable (mark u a i j) := by unfold mark; infer_instance

def pairs (n : ℕ) (u a : Data) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if mark u a i.val j.val then 1 else 0

theorem cell_eq (i : Idx w) : cell (letters w) i.val = 1 ↔ w.get i = .H := by
  simp [cell,letters]

theorem mark_iff (f : Bits (size w)) (i j : Idx w) :
    mark (letters w) (List.ofFn f) i.val j.val ↔
    w.get i = .H ∧ w.get j = .H ∧ i.val+1 < j.val ∧
      Adj (trace (StepCode.parse w f) i.val) (trace (StepCode.parse w f) j.val) := by
  rw [mark,cell_eq i,cell_eq j]
  by_cases h : i.val+1 < j.val
  · have e := displacement f i.val (j.val-i.val) (by omega)
    rw [Nat.add_sub_of_le (by omega : i.val ≤ j.val)] at e
    rw [close_eq,e,Adj]
  simp [h]

theorem pairs_eq (f : Bits (size w)) (h : Valid (StepCode.parse w f)) :
    pairs w.length (letters w) (List.ofFn f) = (walk _ h).score := by
  unfold pairs Fold.score
  simp only [hs,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i hi
    rw [Finset.filter_filter,← Finset.sum_filter]
    simp only [Finset.sum_const,smul_eq_mul,mul_one]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,mark_iff f i j,hi,true_and,walk]
    symm
    apply Finset.mem_filter
  rename_i hi
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (fun h => hi ((mark_iff f i j).mp h).1)

end FccHP.Scan
