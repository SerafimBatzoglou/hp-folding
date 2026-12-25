module

public import FccHP.WordPrintCodes

/-! Print the entire single HP word from the actual indexed edge and code data. No packing or fold witness is involved. -/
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

open Format (letters)

variable {G : ∀ s, Tripartite (Fin (n s)) (g s)}
  {c : ∀ s, Fin (n s) → Fin (p s) → Bits bits}

theorem concat {x y : S → List (List (Tag N))} {L : Alphabet N M K}
    (a : Output src (fun s => padded L (d s) (x s)))
    (b : Output src (fun s => padded L (d s) (y s))) :
    Output src (fun s => padded L (d s) (x s ++ y s)) :=
  (a.append b).congr fun _ => List.flatMap_append.symm

theorem assemble (u : 0 < bits) (a : TorusCost.Plan src G) (v : Value src p)
    (b : Value src d) (h : Codes src c) :
    Output src (fun s => padded (seven bits u) (d s) (((G s).family (c s)).lists u)) := by
  simp only [blocks]
  have l := emit u a v b h 0 (group true)
  have r := emit u a v b h 1 (group false)
  have z := emit u a v b h 2 (fun x y j => acRole (x j) (y j))
  exact concat (concat (concat l r) z) (idleCost u a.count v b)

theorem spacingCost (bits : ℕ) (v : Value src p) (a : Value src g) :
    Value src (fun s => spacing bits (p s) (g s)-1) :=
  ((constant src (10^5)).mul ((a.add (((constant src (period bits)).mul v).mul
    (constant src (cap bits)))).add (constant src 100))).sub (constant src 1)

theorem word (u : 0 < bits) (a : TorusCost.Plan src G) (v : Value src p) (h : Codes src c) :
    Output src (fun s => letters (((G s).family (c s)).word u)) :=
  trim (spacingCost bits v a.count) (assemble u a v (spacingCost bits v a.count) h)

end FccHP.WordPrint
