module

public import SquareFold.RowRepresent

/-! A walk with uniformly bounded crossings yields a path in the row
graph with exactly the original score. Extraneous paths are safe. -/
@[expose] public section
namespace SquareFold.Sweep.Code
open SquareHP Polynomial

noncomputable def countPoly (K : ℕ) : Polynomial ℕ :=
  ((X+1)*(C 8 * (C 3*X+1)))^(2*K+1)

theorem count_eval (w : Word) (K : ℕ) : (countPoly K).eval (input w).length = size w K := by
  simp only [countPoly,eval_pow,eval_mul,eval_add,eval_C,eval_one,eval_X,input_length,size,base]

def rows (w : Word) (K : ℕ) (z : ℕ → ℕ) := fun y => row w K (z y)

structure Route (w : Word) (K : ℕ) (z : ℕ → ℕ) : Prop where
  bounded : ∀ y, y ≤ side w → z y < size w K
  ready : Ready (rows w K z) (side w)

variable {w : Word} {q : Idx w → Site} {K : ℕ} {z : ℕ → ℕ}

theorem complete (h : legal w q) (t : Thin q K) :
    ∃ z, Route w K z ∧ price (rows w K z) (side w) = contacts w q := by
  have b := inside_box h
  have l := box_legal h
  choose z sz eq using represent b l (t.boxed h)
  have e : rows w K z = read (box q) := funext eq
  have r : Records (rows w K z) (side w) (box q) :=
    e.symm ▸ records_read (p := box q) (H := side w) (fun i => (b i).2.2)
  exact ⟨z,⟨fun y _ => sz y,r.ready l⟩,r.exact_price.trans (box_contacts h)⟩

theorem Route.sound (a : Route w K z) :
    ∃ p, Records (rows w K z) (side w) p ∧ legal w (sites p) ∧
      price (rows w K z) (side w) = contacts w (sites p) := by
  obtain ⟨p,d⟩ := a.ready.records
  exact ⟨p,d,d.legal a.ready,d.exact_price⟩

def Best (w : Word) (K : ℕ) (z : ℕ → ℕ) :=
  Route w K z ∧ ∀ z', Route w K z' →
    price (rows w K z') (side w) ≤ price (rows w K z) (side w)

theorem Best.dominates (a : Best w K z) :
    ∃ p, Records (rows w K z) (side w) p ∧ legal w (sites p) ∧
      ∀ q, legal w q → Thin q K → contacts w q ≤ contacts w (sites p) := by
  obtain ⟨p,d,l,e⟩ := a.1.sound
  refine ⟨p,d,l,fun q h t => ?_⟩
  obtain ⟨z',r,v⟩ := complete h t
  exact v.ge.trans ((a.2 _ r).trans e.le)

end SquareFold.Sweep.Code
