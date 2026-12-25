module

public import FccHP.NormalizeIncidence

/-! The two permutations for the powering wrapper, with a predicate on each directed tag. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable (S : Source V A m N)

abbrev Low (m N : ℕ) := Copy m N × Fin degree
abbrev High (m N : ℕ) := Copy m N × Tags

def partner (m N : ℕ) : Equiv.Perm (Low m N) :=
  (swap m N).prodCongr (Equiv.refl _)

def original (x : Copy m N) (p : A × A) : Table.Bit :=
  match (idx m N).symm x with
  | .inl (i,false) => S.graph.test i p
  | _ => 1

def link (i : Fin m) (d : Fin degree) : High m N :=
  (head i,true,true,false,true,d)

def comparePort (e : Low m N) : High m N :=
  (e.1,true,true,false,false,e.2)

variable [DecidableEq V] [DecidableEq A]

def equality := wire (owner S) Mix.global
def motion := rotation (partner m N) (equality S)

def rule : Rule (Copy m N) Tags A
  | (x,true,true,false,true,_), p => original S x p
  | (_,true,true,false,false,_), p => if p.1 = p.2 then 1 else 0
  | _, _ => 1

def graph := baseGraph (motion S) (rule S)

def replicated (f : V → A) (x : Copy m N) := f (owner S x)

omit [DecidableEq A] in
theorem link_end (i : Fin m) (d : Fin degree) :
    (motion S (link i d)).1 = tail i := swap_head i

omit [DecidableEq A] in
theorem compare_end (e : Low m N) :
    (motion S (comparePort e)).1 = (equality S e).1 := rfl

omit [DecidableEq V] [DecidableEq A] in
theorem original_at (i : Fin m) (p : A × A) :
    original S (head i) p = S.graph.test i p := by simp [original,head]

theorem link_holds (u : Copy m N → A) (i : Fin m) (d : Fin degree) :
    (graph S).holds u (link i d) ↔ S.graph.test i (u (head i),u (tail i)) = 1 := by
  change original S (head i) (u (head i),u (motion S (link i d)).1) = 1 ↔ _
  rw [link_end,original_at]

theorem compare_holds (u : Copy m N → A) (e : Low m N) :
    (graph S).holds u (comparePort e) ↔ u e.1 = u (equality S e).1 := by
  change (if u e.1 = u (equality S e).1 then (1:Table.Bit) else 0) = 1 ↔ _
  simp

end FccHP.Normalize
