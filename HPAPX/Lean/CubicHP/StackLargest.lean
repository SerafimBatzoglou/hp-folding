module

public import CubicHP.StackMaskCard

/-! Use the later entry on a tie, exactly as in Graph.bestOf. -/
@[expose] public section
namespace CubicHP.Machine.Stack

namespace Slices
open Amplify
variable {A : Type} {n : ℕ}

def prefer (a b : Finset A) := if b.card < a.card then a else b

def largest (s : Fin n → Finset A) (l : List (Fin n)) :=
  l.foldr (fun i acc => prefer (s i) acc) ∅

def round (s : Fin n → Finset A) (j : ℕ) :=
  largest s ((List.finRange n).drop (n-j))

theorem zero (s : Fin n → Finset A) : round s 0 = ∅ := by
  simp [round,List.drop_of_length_le,largest]

def back (n j : ℕ) (h : j < n) : Fin n := ⟨n-(j+1),by omega⟩

theorem step (s : Fin n → Finset A) (j : ℕ) (h : j < n) :
    round s (j+1) = prefer (s (back n j h)) (round s j) := by
  have e : n-(j+1) < (List.finRange n).length := by simp; omega
  rw [round,List.drop_eq_getElem_cons e,show n-(j+1)+1 = n-j by omega,List.getElem_finRange]
  rfl

theorem done (s : Fin n → Finset A) (j : ℕ) (h : n ≤ j) :
    round s (j+1) = round s j := by
  simp only [round,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (h.trans (Nat.le_succ _))]

theorem best_eq {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)
    (pos : 0 < w) (f : Fold (G.word name)) (l : List (Fin M)) :
    largest (G.slice name pos f) l = G.bestOf name pos f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change prefer _ (largest _ l) = _
    rw [ih,Graph.bestOf]
    rfl

end Slices

end CubicHP.Machine.Stack
