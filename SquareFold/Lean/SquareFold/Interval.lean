module

public import SquareFold.Plan

/-! A uniform algorithm on actual words for any proposed selection
of rank plans. A failed or absent certificate earns zero. -/
@[expose] public section
namespace SquareFold.Circle
open SquareHP

abbrev Picker := (n : ℕ) → (Fin n → ℕ) → Option (Plan n)

def estimate {n : ℕ} (g : Fin n → ℕ) (p : Option (Plan n)) :=
  match p with
  | none => 0
  | some q => if q.accepts g then q.value g else 0

def prediction (f : Picker) : Bound := fun n _ g => estimate g (f n g)

def applyPlan {w : Word} (s : Finset (Idx w)) (p : Option (Plan s.card)) : Fold w :=
  match p with
  | none => line w
  | some q => if h : q.accepts (lower (gap s)) then q.draw h else line w

theorem applied {w : Word} (s : Finset (Idx w)) (p : Option (Plan s.card))
    (sub : s ⊆ hs w) :
    estimate (lower (gap s)) p ≤ (applyPlan s p).score := by
  cases p with
  | none => exact Nat.zero_le _
  | some q =>
    by_cases h : q.accepts (lower (gap s)) = true
    · simp only [estimate,applyPlan,h,↓reduceIte]
      exact q.realizes h sub
    simp [estimate,h]

def candidate (f : Picker) (w : Word) (m j : ℕ) :=
  let s := sample w m j
  if s.card ≤ 52 then applyPlan s (f s.card (lower (gap s))) else line w

/-- Try every required pair of populations. This selection never
inspects another drawing or an optimum as an input. -/
def interval (f : Picker) (w : Word) :=
  Fan.sweep (fun m => Fan.sweep (candidate f w m) 2) 26

theorem realizes (f : Picker) : Realizes (compressed (prediction f)) (interval f) := by
  intro w m j ok h g
  have sz := (length_bound ok (valid_sample ok.1 h g)).2
  unfold interval
  refine le_trans ?_ (Fan.sweep_le _ ok.2.1)
  refine le_trans ?_ (Fan.sweep_le _ ok.2.2.1)
  simp only [candidate,sz,↓reduceIte]
  exact applied _ _ (sample_sub w m j)

theorem sufficient {f : Picker} (cover : FiniteCoverage (prediction f)) :
    IntervalProof (interval f) :=
  interval_of_coverage ((coverage_iff _).mpr cover) (realizes f)

end SquareFold.Circle
