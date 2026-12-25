module

public import SquareFold.EntryBridge

/-! Select a single directed list by its certified half-contact
bill. A single fixed priority suffices for the proved estimate. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

abbrev Draft := List Offer

def prefer (n : ℤ) (a b : Draft) := if bill n a < bill n b then b else a

def winner (n : ℤ) (L : List Draft) := L.foldl (prefer n) []

theorem choose_spec (n : ℤ) (L : List Draft) (s : Draft) :
    let M := L.foldl (prefer n) s
    (M = s ∨ M ∈ L) ∧ bill n s ≤ bill n M ∧ ∀ a ∈ L, bill n a ≤ bill n M := by
  induction L generalizing s with
  | nil => simp
  | cons b L ih =>
    obtain ⟨m,a,c⟩ := ih (prefer n s b)
    have d : s = prefer n s b ∨ b = prefer n s b := by unfold prefer; split <;> simp
    have l : bill n s ≤ bill n (prefer n s b) ∧ bill n b ≤ bill n (prefer n s b) := by
      unfold prefer
      split <;> omega
    simp only [List.foldl_cons,List.mem_cons]
    refine ⟨?_,l.1.trans a,?_⟩
    · rcases m with t|t
      · rw [t]
        exact d.elim (fun e => Or.inl e.symm) (fun e => Or.inr (Or.inl e.symm))
      exact Or.inr (Or.inr t)
    intro x p
    rcases p with rfl|p
    · exact l.2.trans a
    exact c x p

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

def choices := (List.range (units A)).flatMap fun k =>
    [drawnList d h true k false,drawnList d h true k true]

def proposal := winner (Sites.period w) (choices d h)

theorem choices_size : (choices d h).length = 2*units A := by
  have e (L : List ℕ) :
      (L.flatMap fun k => [drawnList d h true k false,drawnList d h true k true]).length =
      2*L.length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp
      omega
  rw [choices,e,List.length_range]

theorem choice_mem {L : Draft} : L ∈ choices d h ↔
    ∃ k < units A, ∃ i, L = drawnList d h true k i := by
  simp only [choices,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false,
    Bool.exists_bool]

theorem proposal_max {k : ℕ} (a : k < units A) (i : Bool) :
    bill (Sites.period w) (drawnList d h true k i) ≤ bill (Sites.period w) (proposal d h) :=
  (choose_spec _ (choices d h) []).2.2 _ ((choice_mem d h).mpr ⟨k,a,i,rfl⟩)

theorem proposal_ok (s : Sides A B) :
    Drawable (Sites.period w) (proposal d h) ∧ ∀ m ∈ proposal d h, Origin A B m := by
  have e : proposal d h = [] ∨ proposal d h ∈ choices d h := (choose_spec _ _ []).1
  rcases e with e|e
  · rw [e]
    exact ⟨⟨by simp,by simp,.nil,.nil,by simp⟩,by simp⟩
  obtain ⟨k,_,i,q⟩ := (choice_mem d h).mp e
  rw [q]
  exact drawnList_ok s d h true k i

end SquareFold.Alignment
