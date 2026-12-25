module

public import CubicHP.Clauses

/-! Two variable choices per occurrence, three satisfying alternatives
    per special pair, and six alternatives for each of two filler pairs. -/
@[expose] public section
namespace CubicHP.Clause
variable {l m : ℕ}

inductive Token (l : ℕ) where
  | choice (i : Occ l) (b : Bit)
  | special (i : Occ l)
  | spare (i : Occ l) (b j : Bit)
  deriving DecidableEq

abbrev Row (l : ℕ) := Occ l ⊕ Occ l
abbrev Alt (l : ℕ) := Occ l × Bit
def size (l : ℕ) := l*3*2
def triples (l : ℕ) := l*3*2 + (l*3 + l*3*2*2)

def tokenSum : Token l ≃ Alt l ⊕ (Occ l ⊕ (Alt l × Bit)) where
  toFun
    | .choice i b => .inl (i,b)
    | .special i => .inr (.inl i)
    | .spare i b j => .inr (.inr ((i,b),j))
  invFun
    | .inl (i,b) => .choice i b
    | .inr (.inl i) => .special i
    | .inr (.inr ((i,b),j)) => .spare i b j
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (x|x|x) <;> rfl

def rows : Row l ≃ Fin (size l) :=
  ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by unfold size; omega))

def alts : Alt l ≃ Fin (size l) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def serial : Token l ≃ Fin (triples l) :=
  tokenSum.trans ((Equiv.sumCongr alts ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr alts (Equiv.refl _)).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv)

open Token
def first : Token l → Row l
  | choice i _ => .inl i
  | special i => .inr (i.1,0)
  | spare i _ j => .inr (i.1,fill j)

variable {F : Formula l m} (C : Cycle F)
def step (i : Occ l) (b : Bit) := if b = 1 then i else C.next i
def second : Token l → Row l
  | choice i b => .inl (step C i b)
  | special i => .inr (i.1,0)
  | spare i _ j => .inr (i.1,fill j)

def third (F : Formula l m) : Token l → Alt l
  | choice i b => (i,neg b)
  | special i => (i,F.sign i)
  | spare i b _ => (i,b)

def system : Patch.System (triples l) (size l) := fun t h =>
  let a := serial.symm t
  if h = 0 then rows (first a)
  else if h = 1 then rows (second C a)
  else alts (third F a)

theorem first_eq (t : Token l) : system C (serial t) 0 = rows (first t) := by
  simp [system]
theorem second_eq (t : Token l) : system C (serial t) 1 = rows (second C t) := by
  simp [system]
theorem third_eq (t : Token l) : system C (serial t) 2 = alts (third F t) := by
  simp [system]

end CubicHP.Clause
