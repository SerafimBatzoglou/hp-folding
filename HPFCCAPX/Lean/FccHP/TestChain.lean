module

public import FccHP.TestSystem

/-! A private prefix-match chain for every input pattern. The final
clause forbids an exact match precisely for rejected patterns. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

def old (m w : ℕ) (x : Fin v) := label v m w (.inl x)
def flag (v : ℕ) (i : Fin m) (p : Pattern w) (j : Fin (w+1)) :=
  label v m w (.inr ((i,p),j))

def clause (i : Fin m) (p : Pattern w) (s : Step w) := row m w ((i,p),s)

def literal (T : System v m w) (d : Fin 3) : Row m w → Fin (vars v m w) × Bool
  | ((i,p),.inl false) => (flag v i p 0,true)
  | ((i,p),.inl true) => (flag v i p (Fin.last w),if d = 0 then T.accepts i p else false)
  | ((i,p),.inr j) =>
    if d = 0 then (flag v i p j.castSucc,false)
    else if d = 1 then (old m w (T.name i j),!p j)
    else (flag v i p j.succ,true)

def build (T : System v m w) : Clause.Formula (vars v m w) (length m w) :=
  let lit := fun x : Occ (length m w) => literal T x.2 ((row m w).symm x.1)
  ⟨fun x => (lit x).1,fun x => (lit x).2⟩

def restrict (m w : ℕ) (b : Assignment (vars v m w)) (x : Fin v) := b (old m w x)

variable {b : Assignment (vars v m w)}

theorem good (s : Step w) : Good (build T) b (clause i p s) ↔
    ∃ d, b (literal T d ((i,p),s)).1 = (literal T d ((i,p),s)).2 := by
  simp [Good,build,clause]

theorem start : Good (build T) b (clause i p (.inl false)) ↔ b (flag v i p 0) = true := by
  rw [good]
  simp [literal]

theorem finish : Good (build T) b (clause i p (.inl true)) ↔
    T.accepts i p = true ∨ b (flag v i p (Fin.last w)) = false := by
  rw [good]
  simp only [literal]
  constructor
  · rintro ⟨d,e⟩
    cases h : T.accepts i p
    · right; simpa [h] using e
    left; rfl
  rintro (h | h)
  · cases b (flag v i p (Fin.last w))
    · exact ⟨1,by simp⟩
    exact ⟨0,by simp [h]⟩
  exact ⟨1,by simp [h]⟩

theorem step (j : Fin w) : Good (build T) b (clause i p (.inr j)) ↔
    b (flag v i p j.castSucc) = false ∨ input T (restrict m w b) i j ≠ p j ∨
      b (flag v i p j.succ) = true := by
  rw [good]
  constructor
  · rintro ⟨d,e⟩
    rcases three d with rfl | rfl | rfl
    · exact .inl e
    · right; left
      have h : input T (restrict m w b) i j = (!p j) := e
      simp [h]
    exact .inr (.inr e)
  rintro (h | h | h)
  · exact ⟨0,h⟩
  · refine ⟨1,?_⟩
    change input T (restrict m w b) i j = (!p j)
    cases a : p j <;> simp_all
  exact ⟨2,h⟩

end FccHP.Test
