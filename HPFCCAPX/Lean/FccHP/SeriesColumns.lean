module

public import FccHP.SeriesEnds

/-! Compile the three gate columns by the same list operations. Nested lists of gates become nested sums over bit fields. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

open Flat

inductive Part where | left | right | op

def field : Part → Node → Data
  | .left => leftPart
  | .right => rightPart
  | .op => bits

def Columns (C : Context S) (l b : ℕ) (g : S → List Node) :=
  ∀ p, Word C l b (fun s => (g s).flatMap (field p))

variable {C : Context S} {f g : S → List Node}

theorem Columns.widen (p : Columns C l b f) (h : l ≤ m) (e : b ≤ c) :
    Columns C m c f := fun j => (p j).widen h e

theorem Columns.congr (p : Columns C l b f) (e : ∀ x, f x = g x) :
    Columns C l b g := (funext e) ▸ p

theorem Columns.append (p : Columns C l b f) (q : Columns C m c g) (h : l < 50) :
    Columns C (max l (m+1)) (max b (max c 52+1)) (fun s => f s ++ g s) :=
  fun j => ((p j).append (q j) h).congr (fun _ => List.flatMap_append.symm)

def group (N : S → ℕ) (F : Index N → List Node) (s : S) :=
  (List.ofFn fun i => F ⟨s,i⟩).flatten

theorem field_group (N : S → ℕ) (F : Index N → List Node) (p : Part) (s : S) :
    (group N F s).flatMap (field p) =
      each N (fun x => (F x).flatMap (field p)) s := by
  have eq (l : List (List Node)) :
      l.flatten.flatMap (field p) = (l.map (fun ns => ns.flatMap (field p))).flatten := by
    induction l <;> simp [*]
  rw [group,eq,List.map_ofFn]
  rfl

theorem Columns.each {N : S → ℕ} {F : Index N → List Node}
    (p : Num C n N) (w : Columns (C.child N) l b F) (hl : l+2 < 50) :
    Columns C (max n l+2) (max n (max b 52)+2) (group N F) :=
  fun j => (Word.each p (w j) hl).congr fun s => (field_group _ _ _ s).symm

theorem Columns.data (p : Columns C l b f) (h : l+1 < 50) (v : 52 ≤ b) :
    Word C (l+1) (b+1) (fun s => Flat.data (f s)) := by
  have a := (p .left).append (p .right) (by omega)
  exact (a.append (p .op) (by omega)).widen (by omega) (by omega)

end FccHP.Series
