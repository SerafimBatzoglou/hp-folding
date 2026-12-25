module

public import SquareFold.CenterPrice

/-! Combine witnesses by the actual selection score. Keep the first
in a tie. Both families remain valid when a further candidate wins. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

variable {w : Word} {c : ℕ} {f g : Fold w} {A B : Finset (Idx w)}
  {rev m : Bool} {u v : ℤ}

def selectFold (c : ℕ) (f g : Fold w) :=
  if paid f (selected w c) < paid g (selected w c) then g else f

theorem select_paid (c : ℕ) (f g : Fold w) :
    paid (selectFold c f g) (selected w c) =
      max (paid f (selected w c)) (paid g (selected w c)) := by
  unfold selectFold
  split <;> omega

theorem select_score (c : ℕ) (f g : Fold w) :
    score c (selectFold c f g) = max (score c f) (score c g) := by
  unfold score
  rw [select_paid]
  omega

theorem runPrice.raise (h : runPrice rev A B u m) (e : u ≤ v) : runPrice rev A B v m := by
  intro k hk
  exact (h k hk).trans (by omega)

/-- Joint price tests on the full arms and on the fixed centers
against the full opposite arm. Both use the same score. -/
structure Joint (A B : Finset (Idx w)) (v : ℤ) : Prop where
  ordinary : ∀ m, runPrice (preferred A B) A B v m
  reduced : ∀ m, runPrice false (centers A) B v m

theorem Joint.raise (h : Joint A B u) (e : u ≤ v) : Joint A B v :=
  ⟨fun m => (h.ordinary m).raise e,fun m => (h.reduced m).raise e⟩

def jointAt (c : ℕ) (f : Fold w) :=
  Joint (arms w c).1 (arms w c).2 (score c f)

theorem jointAt.more (h : jointAt c f) (g : Fold w) : jointAt c (selectFold c f g) :=
  Joint.raise h (by rw [select_score]; exact le_max_left _ _)

theorem joint_witness (w : Word) (c : ℕ) : ∃ f : Fold w, jointAt c f := by
  obtain ⟨a,l⟩ := insertion_witness w c
  obtain ⟨b,r⟩ := Sites.subset_witness (w := w) (c := c) false
    (center_sub (arms w c).1) (Finset.Subset.refl _)
  exact ⟨selectFold c a b,
    fun m => (l m).raise (by rw [select_score]; exact le_max_left _ _),
    fun m => (r m).raise (by rw [select_score]; exact le_max_right _ _)⟩

def HardCenter (A B : Finset (Idx w)) (v : ℤ) :=
  units B < units A ∧ 2*allowance A B < residual A B v

theorem Joint.center (h : Joint A B v) (d : Disjoint A B) (a : units B ≤ units A)
    (hard : HardCenter A B v → directedCost A B v ≤ 4*allowance A B) :
    directedCost A B v ≤ 4*allowance A B := by
  have b := h.reduced false
  rcases eq_or_lt_of_le a with e|l
  · have := center_equal d b e.symm
    have : 0 ≤ allowance A B := by unfold allowance; omega
    omega
  by_cases t : 2*allowance A B < residual A B v
  · exact hard ⟨l,t⟩
  have := center_estimate d b
  omega

end SquareFold.Units
