module

public import SquareFold.PriorFilter
public import SquareFold.PriorBridge

/-! Select the maximum net charge, retaining the first proposal
on ties. A fold for this one shift pays every request at the
same selection size. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

abbrev Trial := Bool × ℕ

def trials (a : ℕ) : List Trial :=
  (List.range a).flatMap fun k => [(false,k),(true,k)]

theorem trials_length (a : ℕ) : (trials a).length = 2*a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [trials,List.range_succ,List.flatMap_append,List.length_append]
    change (trials a).length + 2 = _
    omega

theorem trials_mem {a k : ℕ} (u : Bool) (e : k < a) : (u,k) ∈ trials a := by
  apply List.mem_flatMap.mpr
  exact ⟨_,List.mem_range.mpr e,by cases u <;> simp⟩

def prefer (v : Trial → ℤ) (a b : Trial) := if v a < v b then b else a

theorem fold_max (v : Trial → ℤ) (L : List Trial) (a : Trial) :
    v a ≤ v (L.foldl (prefer v) a) ∧ ∀ b ∈ L, v b ≤ v (L.foldl (prefer v) a) := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih =>
    obtain ⟨e,l⟩ := ih (prefer v a b)
    have q : v a ≤ v (prefer v a b) ∧ v b ≤ v (prefer v a b) := by
      unfold prefer
      split <;> omega
    rw [List.foldl_cons]
    exact ⟨q.1.trans e,fun x i => (List.mem_cons.mp i).elim (fun t => t ▸ q.2.trans e) (l x)⟩

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

def value (z : Trial) := tally (plan d h z.1 z.2) (net (rule d h))

def best := (trials (units A)).foldl (prefer (value d h)) (false,0)

theorem best_max (u : Bool) {k : ℕ} (e : k < units A) :
    value d h (u,k) ≤ value d h (best d h) :=
  (fold_max _ _ _).2 _ (trials_mem u e)

theorem best_fold (s : Sides A B) :
    ∃ f : Fold w, value d h (best d h) ≤ 2*(2*(paid f (A ∪ B):ℤ)+1) :=
  shift_witness d h _ _ s

def Pays (draw : Candidate) :=
  ∀ w c, ∀ h : units (arms w c).2 < units (arms w c).1,
    value (arms_disjoint w c) h (best (arms_disjoint w c) h) ≤
      2*(2*(paid (draw w c) (selected w c):ℤ)+1)

theorem single_winner (w : Word) (c : ℕ) :
    ∃ f : Fold w, ∀ h : units (arms w c).2 < units (arms w c).1,
      value (arms_disjoint w c) h (best (arms_disjoint w c) h) ≤
        2*(2*(paid f (selected w c):ℤ)+1) := by
  by_cases h : units (arms w c).2 < units (arms w c).1
  · obtain ⟨f,l⟩ := best_fold (arms_disjoint w c) h (arm_sides w c)
    have eq : (arms w c).1 ∪ (arms w c).2 = selected w c := by
      unfold arms selected
      dsimp only
      split
      · rfl
      exact Finset.union_comm _ _
    rw [eq] at l
    exact ⟨f,fun _ => l⟩
  exact ⟨line w,fun p => (h p).elim⟩

theorem winner_exists : ∃ draw : Candidate, Pays draw :=
  ⟨fun w c => Classical.choose (single_winner w c),
    fun w c => Classical.choose_spec (single_winner w c)⟩

end SquareFold.Prior
