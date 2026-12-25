module

public import CubicHP.Runs

/-! The compiler from lists of dimer counts to one explicit, P-capped word. -/
@[expose] public section
namespace CubicHP
open Letter

structure Strand where
  white : Bool
  gates : List ℕ
  deriving Repr

namespace Spell

def dimers : ℕ → Word → Word
  | 0, v => v
  | n+1, v => P::H::H::P::P::dimers n v

/-- The suffix supplies the first P immediately before the next triple. -/
def through : List ℕ → Word → Word
  | [], v => v
  | q::qs, v => P::H::H::H::P::P::dimers q (through qs v)

theorem dimers_syntax (n : ℕ) {v : Word} (h : Syntax v) : Syntax (dimers n v) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.two

theorem through_syntax (qs : List ℕ) {v : Word} (h : Syntax v) : Syntax (through qs v) := by
  induction qs with
  | nil => exact h
  | cons q qs ih => exact (dimers_syntax q ih).three

theorem dimers_length (n : ℕ) (v : Word) : (dimers n v).length = 5*n + v.length := by
  induction n with
  | zero => simp [dimers]
  | succ n ih => simp only [dimers,List.length_cons,ih]; omega

def span (qs : List ℕ) := (qs.map fun q => 6+5*q).sum

theorem through_length (qs : List ℕ) (v : Word) :
    (through qs v).length = span qs + v.length := by
  induction qs with
  | nil => simp [through,span]
  | cons q qs ih =>
    simp only [through, List.length_cons, dimers_length, ih, span, List.map_cons, List.sum_cons]
    omega

def steps (g m : ℕ) (s t : Strand) : ℕ :=
  10000*(g+m+10) + if s.white = t.white then 0 else 1

theorem steps_parity (g m : ℕ) (s t : Strand) :
    steps g m s t % 2 = if s.white = t.white then 0 else 1 := by
  unfold steps
  split <;> omega

/-- The first argument of each recursive call is a whole strand. Each
    internal separator contributes two explicit P letters, padding, and
    the leading P of the following word. -/
def emit (g m : ℕ) : Strand → List Strand → Word
  | s, [] => through s.gates [P,H,H,H,P]
  | s, t::ts =>
    through s.gates (P::H::H::H::P::P::
      (List.replicate (steps g m s t - 4) P ++ emit g m t ts))

theorem emit_syntax (g m : ℕ) (s : Strand) (ss : List Strand) : Syntax (emit g m s ss) := by
  induction ss generalizing s with
  | nil => exact through_syntax s.gates final_triple
  | cons t ts ih => exact through_syntax _ (((ih t).pads _).three)

theorem emit_length_cons (g m : ℕ) (s t : Strand) (ts : List Strand) :
    (emit g m s (t::ts)).length =
    span s.gates + 2 + steps g m s t + (emit g m t ts).length := by
  have h : 4 ≤ steps g m s t := by unfold steps; omega
  rw [emit,through_length]
  simp only [List.length_cons,List.length_append,List.length_replicate]
  omega

def word (g m : ℕ) : List Strand → Word
  | [] => [P]
  | s::ss => emit g m s ss

theorem syntax_word (g m : ℕ) (ss : List Strand) : Syntax (word g m ss) := by
  cases ss with
  | cons s ss => exact emit_syntax g m s ss
  | nil =>
    have ew : Windows [] := by simp [Windows,Hot]
    have ee : Ends [] := by simp [Ends,Hot]
    exact ⟨by simp [word],show Ends [P] from by simp [ends_cons,ee],
      show Windows [P] from by simp [windows_cons,ew,Hot]⟩

end Spell
end CubicHP
