module

public import HP3D.SheetTable

/-! Identify the polynomial as a multiset including each sign, multiplicity and repeated factor in the reference numbering. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

namespace Poly

def insertBy {α : Type} (p : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | x::xs => if p a x then a::x::xs else x::insertBy p a xs

def orderBy {α : Type} (p : α → α → Bool) := List.foldr (insertBy p) []

theorem reorder {α : Type} (p : α → α → Bool) (l : List α) :
    (orderBy p l).Perm l := by
  have aux (a : α) (ls : List α) : (insertBy p a ls).Perm (a::ls) := by
    induction ls with
    | nil => exact .refl _
    | cons x xs ih =>
      rw [insertBy]
      split
      · exact .refl _
      exact (ih.cons x).trans (.swap a x xs)
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (aux x _).trans (ih.cons x)

abbrev Row := ℤ × List ℕ

def rename (t : Term) : Row :=
  (t.1,orderBy (fun a b => decide (a ≤ b)) (t.2.map fun k => column k.1 k.2))
def precedes (x y : Row) := x.2.lex y.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exact_table : orderBy precedes (sheet.map rename) = reference := by decide +kernel

def term (z : ℕ → ℝ) (r : Row) : ℝ := r.1 * (r.2.map z).prod
def evaluate (z : ℕ → ℝ) := (reference.map (term z)).sum
def pull (z : ℕ → ℝ) : Values := fun b k => z (column b k)

theorem term_eq (z : ℕ → ℝ) (t : Term) : term z (rename t) = mono (pull z) t := by
  simp only [term,rename,mono]
  rw [((reorder _ _).map z).prod_eq,List.map_map]
  rfl

theorem evaluate_eq (z : ℕ → ℝ) : evaluate z = value (pull z) sheet := by
  rw [evaluate,← exact_table,((reorder _ _).map (term z)).sum_eq,List.map_map]
  simp only [Function.comp_def,term_eq,value]

theorem on_indices {w v : Values} (h : ∀ i, ∀ k ∈ indices, w i k = v i k) :
    value w sheet = value v sheet := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  unfold mono
  congr 2
  apply List.map_congr_left
  intro k hk
  exact h _ _ (by
    rw [indices,List.mem_eraseDups,List.mem_flatMap]
    exact ⟨t,ht,List.mem_map.mpr ⟨k,hk,rfl⟩⟩)

theorem projected (L : Limit) (z : ℕ → ℝ)
    (h : ∀ i, ∀ k ∈ indices, counts L i k = z (column i k)) :
    28 + 8*L.rate positive + evaluate z ≤ 8*L.Q := by
  rw [evaluate_eq,← on_indices (v:=pull z) (w:=counts L) h]
  exact offer L

end Poly

end Mask
end Local
end
end HP3D.Profile
