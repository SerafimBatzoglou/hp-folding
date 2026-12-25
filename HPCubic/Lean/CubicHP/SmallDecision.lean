module

public import CubicHP.FinalDouble

/-! One polynomial-size decision interface for all short pieces.
Loan eligibility comes from the state of the preceding piece. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
noncomputable section
open Suffix Mixed

def reserve (i n u : ℕ) := if i+1 < n then u%2 else 0
def phase (u b : ℕ) : Fin 4 := ⟨(u/2-b)%4,by omega⟩

abbrev Key := Row × Fin 4

def key (p : ℕ → Prop) (t : ℕ → ℕ) (n u : ℕ) : Key :=
  let i := prev p n
  let b := reserve i n u
  (row p t i n b,phase u b)

def select (a : Key) := optimize a.1 0 a.2.val a.1.len

def decidePiece (p : ℕ → Prop) (t y : ℕ → ℕ) (n u : ℕ) : Decision :=
  let a := key p t n u
  ⟨emitted (select a) - reserve (prev p n) n u, y n, value a.1 0 (select a)⟩

theorem reserve_le (i n u : ℕ) : reserve i n u ≤ 1 := by
  unfold reserve
  split <;> omega

theorem selected (a : Key) : Allowed a.1 0 a.2.val a.1.len (select a) :=
  optimized _ _ _ _

variable {p : ℕ → Prop} {i n u : ℕ} {t y : ℕ → ℕ}

theorem shape (h : Piece p (prev p n) n) (b : Double.size p n < 228) (u : ℕ) :
    Small p (prev p n) n (reserve (prev p n) n u) :=
  ⟨h,b,reserve_le _ _ _⟩

theorem returned (h : Piece p (prev p n) n) (b : Double.size p n < 228)
    (t y : ℕ → ℕ) (u : ℕ) :
    1 ≤ (decidePiece p t y n u).added ∧
    (decidePiece p t y n u).added ≤ Double.size p n ∧
    (decidePiece p t y n u).added ≤ 227 := by
  have e : (key p t n u).1.len = Double.size p n + reserve (prev p n) n u :=
    (shape h b u).len t
  have x := (selected (key p t n u)).bounds
  have z : 0 < Double.size p n := h.counts.1
  have := reserve_le (prev p n) n u
  simp only [decidePiece]
  omega

theorem payment (h : Piece p (prev p n) n) (b : Double.size p n < 228)
    (t y : ℕ → ℕ) (u : ℕ) :
    let l := reserve (prev p n) n u
    (decidePiece p t y n u).payment =
      best (row p t (prev p n) n l) 0 (phase u l).val (Double.size p n + l) := by
  unfold decidePiece select key
  dsimp only
  rw [(shape h b u).len t]
  rfl

theorem long_good (a : Piece p (prev p n) n) (b : Double.size p n < 228)
    (l : 191 ≤ Double.size p n + reserve (prev p n) n u) (t y : ℕ → ℕ) :
    Double.Good p n u (decidePiece p t y n u) := by
  obtain ⟨x,f,g⟩ := returned a b t y u
  refine ⟨x,f,g,?_⟩
  rw [payment a b]
  exact (shape a b u).long_local t (phase u _).isLt l _ _

theorem no_payment (a : Piece p (prev p n) n) (b : Double.size p n < 228)
    (z : (decidePiece p t y n u).payment = 0) :
    select (key p t n u) = straight (key p t n u).1.len ∧
    (decidePiece p t y n u).added = Double.size p n := by
  have e := (selected (key p t n u)).free z
  refine ⟨e,?_⟩
  have f : (key p t n u).1.len = Double.size p n + reserve (prev p n) n u :=
    (shape a b u).len t
  simp only [decidePiece,e,straight_size,f,Nat.add_sub_cancel]

end
end CubicHP.Ratio.LocalPlan
