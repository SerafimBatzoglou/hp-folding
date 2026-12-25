module

public import FccHP.WordPrintStreams

/-! Separate the AB and BC outer streams in their defined order, then AC and exactly seven idle strands per edge. -/
@[expose] public section
namespace FccHP.WordPrint
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Seven Alphabet
open Format (Input)
open Column (reindex Read)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {bits : ℕ} {p g d : S → ℕ} {pos : 0 < bits}

variable (f : Family bits K M) (u : 0 < bits)

def group (b : Bool) (x y : Bits bits) := (Outer.mk b x y).role

def outer (a : EdgeData bits M K) (b : Bool) (u : 0 < bits) (i : Fin K) :=
  stream (fun j => packet u (group b (a i j).1 (a i j).2))

theorem split :
    List.ofFn (f.outerList u) = List.ofFn (outer f.ab true u) ++ List.ofFn (outer f.bc false u) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,two_mul]
  intro i h w
  simp only [List.length_ofFn,List.length_append] at h w
  by_cases q : i < M
  · rw [List.getElem_append_left (by simpa using q),List.getElem_ofFn,List.getElem_ofFn]
    exact congrArg Seven.stream (funext fun j => congrArg (packet u)
      (congrArg Outer.role (f.outer_ab ⟨i,q⟩ j)))
  rw [List.getElem_append_right (by simpa using not_lt.mp q),List.getElem_ofFn,List.getElem_ofFn]
  let x : Fin M := ⟨i-M,by omega⟩
  have e : (⟨i,h⟩ : Fin (2*M)) = ⟨M+x.val,by have := x.isLt; omega⟩ :=
    Fin.ext (by simp only [x]; omega)
  rw [e]
  simp only [List.length_ofFn]
  exact congrArg Seven.stream (funext fun j => congrArg (packet u)
    (congrArg Outer.role (f.outer_bc x j)))

theorem blocks :
    f.lists u = ((List.ofFn (outer f.ab true u) ++ List.ofFn (outer f.bc false u)) ++
      List.ofFn (f.centerList u)) ++
      List.ofFn (fun _ : Fin (7*M) => Family.idleList u K) := by
  rw [Family.lists,split,List.ofFn_const]

end FccHP.WordPrint
