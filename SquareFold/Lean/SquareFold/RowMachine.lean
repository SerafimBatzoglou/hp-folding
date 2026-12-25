module

public import SquareFold.RowAnswer
public import CubicHP.StackAllIndices
public import CubicHP.StackScores
public import CubicHP.StackSearch

/-! Machine certificates for the tests used in the row program.
A check computes one output bit from the given tape. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open CubicHP.Machine CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}

def Check (k : U → R) (x : U → Tape) (P : U → Prop) :=
  ∃ f : U → Bool, Fast k x (fun u => [f u]) ∧ ∀ u, f u ↔ P u

namespace Check
variable {P Q : U → Prop} {m n : U → ℕ}

theorem bit {b : U → Bool} (h : Fast k x (fun u => [b u])) : Check k x (fun u => b u) :=
  ⟨b,h,fun _ => Iff.rfl⟩

theorem of_decide [DecidablePred P] (h : Fast k x (fun u => [decide (P u)])) :
    Check k x P := ⟨_,h,fun _ => decide_eq_true_iff⟩

theorem out (h : Check k x P) [DecidablePred P] : Fast k x (fun u => [decide (P u)]) := by
  obtain ⟨f,d,t⟩ := h
  exact d.congr fun u => by simp [← t u]

theorem change (h : Check k x P) (e : ∀ u, P u ↔ Q u) : Check k x Q := by
  obtain ⟨f,d,t⟩ := h
  exact ⟨f,d,fun u => (t u).trans (e u)⟩

theorem neg (h : Check k x P) : Check k x (fun u => ¬P u) := by
  obtain ⟨f,d,t⟩ := h
  exact ⟨fun u => !(f u),d.map (!·),fun u => by simp [← t u]⟩

theorem both (h : Check k x P) (g : Check k x Q) : Check k x (fun u => P u ∧ Q u) := by
  obtain ⟨f,d,t⟩ := h
  obtain ⟨b,e,l⟩ := g
  exact ⟨_,d.andBits e,fun u => by simp [t u,l u]⟩

theorem either (h : Check k x P) (g : Check k x Q) : Check k x (fun u => P u ∨ Q u) := by
  obtain ⟨f,d,t⟩ := h
  obtain ⟨b,e,l⟩ := g
  exact ⟨_,d.orBits e,fun u => by simp [t u,l u]⟩

theorem imp (h : Check k x P) (g : Check k x Q) : Check k x (fun u => P u → Q u) :=
  (h.neg.either g).change fun _ => or_iff_not_imp_left.trans (by simp)

theorem same (h : Check k x P) (g : Check k x Q) : Check k x (fun u => P u ↔ Q u) :=
  ((h.imp g).both (g.imp h)).change fun _ => iff_iff_implies_and_implies.symm

theorem eq (a : Count k x n) (b : Count k x m) : Check k x (fun u => n u = m u) :=
  of_decide (a.eq b)

theorem le (a : Count k x n) (b : Count k x m) : Check k x (fun u => n u ≤ m u) :=
  of_decide (a.le b)

theorem lt (a : Count k x n) (b : Count k x m) : Check k x (fun u => n u < m u) :=
  le a.succ b

theorem choose (h : Check k x P) [DecidablePred P] (a : Count k x n) (b : Count k x m) :
    Count k x (fun u => if P u then n u else m u) :=
  (Count.choose h.out a b).congr fun _ => by simp

end Check

end SquareFold.Sweep.Time
