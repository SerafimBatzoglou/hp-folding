module

public import FccHP.VerifierState

/-! Append a binary gate to a circuit without renumbering any earlier wire. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

def keep : Wire t n → Wire t (n+1) := Sum.map id Fin.castSucc

/-- Direct dispatch on the new last gate. A reverse induction would evaluate many
    unused branches in a strict interpreter, recursively traversing older tables. -/
def selectGate (x : X) (f : Fin n → X) (i : Fin (n+1)) :=
  if h : i.val < n then f ⟨i.val,h⟩ else x

@[simp] theorem selectGate_last (x : X) (f : Fin n → X) :
    selectGate x f (Fin.last n) = x := dite_eq_right (Nat.lt_irrefl _)

@[simp] theorem selectGate_old (x : X) (f : Fin n → X) (i : Fin n) :
    selectGate x f i.castSucc = f i := dite_eq_left i.isLt

theorem selectGate_eq (x : X) (f : Fin n → X) (i : Fin (n+1)) :
    selectGate x f i = Fin.lastCases (motive := fun _ => X) x f i := by
  cases i using Fin.lastCases <;> simp

def side (f : Fin n → Wire t n) (x : Wire t n) (i : Fin (n+1)) :=
  selectGate (keep x) (fun j => keep (f j)) i

theorem less (f : Fin n → Wire t n) (x : Wire t n) (lt : ∀ i, earlier i (f i))
    (i : Fin (n+1)) : earlier i (side f x i) := by
  cases i using Fin.lastCases with
  | last =>
    cases x with
    | inl j => simp [side,keep,earlier]
    | inr j => simp [side,keep,earlier]
  | cast j =>
    have e := lt j
    simp only [side,selectGate_old]
    cases h : f j <;> simp [h,keep,earlier] at e ⊢
    exact e

def push (C : Circuit t n) (x y : Wire t n) (op : Bool → Bool → Bool) :
    Circuit t (n+1) where
  left := side C.left x
  right := side C.right y
  op i := selectGate op C.op i
  out := .inr (Fin.last n)
  left_lt := less _ _ C.left_lt
  right_lt := less _ _ C.right_lt
end FccHP.Valuation
