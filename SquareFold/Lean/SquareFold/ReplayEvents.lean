module

public import SquareFold.ReplayAlphabet

/-! From ordinary matches, reversed blocks and a possible marked
terminal to the two scheduling alphabets. The balance carried by
a marked block pays for the return to ordinary orientation. -/
@[expose] public section
namespace SquareFold.Replay
open SquareFold.Units.Tag

inductive Event where
  | pair (i j : T)
  | back (leftShort rightShort : Bool)
  | last (i j : T)
deriving Repr, DecidableEq

def backFeed (marked : Bool) (m : ℕ) (a b : Bool) : Feed :=
  if crossed m then ⟨2,[if a then 2 else 4],[if b then 2 else 4],2⟩
  else ⟨if m = 3 then 1 else 2,[4],[4],if marked then 3 else 4⟩

def translate (marked : Bool) (m : ℕ) : Event → Feed
  | .pair i j => if m = 0 then ordinary marked i j else beginning i j
  | .back a b => backFeed marked m a b
  | .last i j => if m = 0 then ending i j else beginning 0 0

/-- The final unmarked overlap is omitted. A marked overlap at the
root uses the score-two convention outside the scheduling theorem. -/
def admissible (marked : Bool) (m : ℕ) (e : Event) :=
  m ≤ 3 ∧ match e with
  | .last _ _ => marked = true ∧ m ≠ 3
  | _ => True

def dues (marked : Bool) (m : ℕ) : Event → ℤ
  | .pair i j => price i j + if marked && crossed m then 2
      else if marked && m == 0 then bonus i j else 0
  | .back _ _ => if crossed m then 2 else if marked then 1 else 4
  | .last i j => terminal i j

def reserve (marked : Bool) (m : ℕ) : ℤ := if marked && crossed m then 2 else 0

theorem back_mem (marked : Bool) (m : ℕ) (a b : Bool) :
    backFeed marked m a b ∈ blockInputs marked m := by
  by_cases h : crossed m = true
  · cases a <;> cases b <;> simp [backFeed,blockInputs,cross,h]
  simp [backFeed,blockInputs,h]

theorem ord_mem (marked : Bool) (i j : T) : ordinary marked i j ∈ inputs marked 0 := by
  have a := ordinary_checked marked i j
  simp only [ordinaryTest,Bool.and_eq_true] at a
  exact List.contains_iff_mem.mp a.1.1.1

theorem ord_cost (marked : Bool) (i j : T) :
    (ordinary marked i j).price = price i j + if marked then bonus i j else 0 := by
  have a := ordinary_checked marked i j
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).2

theorem tag_bound : ∀ i j : T, bonus i j ≤ 2 ∧ terminal i j ≤ 4 := by decide +kernel

theorem offered {marked : Bool} {m : ℕ} {e : Event} (ok : admissible marked m e) :
    translate marked m e ∈ inputs marked m := by
  obtain ⟨hm,h⟩ := ok
  cases e with
  | pair i j =>
    rw [translate]
    split
    · subst m
      exact ord_mem _ _ _
    exact start_allowed _ _ _ ‹_› (by omega)
  | back a b =>
    rw [translate,inputs,ite_eq_right (by omega : m ≠ 4)]
    exact List.mem_append_left _ (List.mem_append_right _ (back_mem _ _ _ _))
  | last i j =>
    change marked = true ∧ m ≠ 3 at h
    rw [translate,h.1]
    split
    · subst m
      exact List.contains_iff_mem.mp (terminal_checked i j).1
    exact start_allowed _ _ _ ‹_› (by omega)

theorem budget {marked : Bool} {m : ℕ} {e : Event} (ok : admissible marked m e) :
    dues marked m e + reserve marked (translate marked m e).mode ≤
      (translate marked m e).price + reserve marked m := by
  obtain ⟨hm,h⟩ := ok
  cases e with
  | pair i j =>
    by_cases z : m = 0
    · subst m
      have eq : (ordinary marked i j).mode = 0 := rfl
      simp only [translate,↓reduceIte,eq,ord_cost,dues]
      cases marked <;> simp [crossed]
    have eq : (beginning i j).mode = 0 := rfl
    have modes : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases modes with rfl|rfl|rfl <;> cases marked <;>
      simp [translate,dues,reserve,crossed,eq,(begin_checked i j).2]
  | back a b =>
    have modes : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases modes with rfl|rfl|rfl|rfl <;> cases marked <;>
      simp [translate,backFeed,dues,reserve,crossed]
  | last i j =>
    change marked = true ∧ m ≠ 3 at h
    have e : (ending i j).mode = 4 := rfl
    have b : (beginning 0 0).price = 3 := rfl
    have a : (beginning 0 0).mode = 0 := rfl
    have modes : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    have := (tag_bound i j).2
    have := (terminal_checked i j).2
    rcases modes with rfl|rfl|rfl <;>
      simp [translate,dues,reserve,crossed,e,a,b,h.1] <;> omega

end SquareFold.Replay
