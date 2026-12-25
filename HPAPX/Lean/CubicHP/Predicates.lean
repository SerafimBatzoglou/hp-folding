module

public import CubicHP.ThreeReduction

/-! Boolean constraints of common arity. For every input pattern,
    build two unit clauses and a chain of k ternary clauses. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

structure Tests (l m k : ℕ) where
  address : Fin l → Fin k → Fin m
  accepts : Fin l → Assignment k → Bool

abbrev Block (l k : ℕ) := Fin l × Assignment k
abbrev Row (k : ℕ) := Fin 2 ⊕ Fin k
def factor (k : ℕ) := 2^k*(2+k)
def vars (l m k : ℕ) := m+(l*2^k)*(k+1)
variable {l m k : ℕ}

def blocks : Block l k ≃ Fin (l*2^k) :=
  (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv
def number : Block l k × Row k ≃ Fin (l*factor k) :=
  ((Equiv.prodCongr blocks finSumFinEquiv).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_assoc ..))
def wire : Fin m ⊕ (Block l k × Fin (k+1)) ≃ Fin (vars l m k) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr blocks (Equiv.refl _)).trans
    finProdFinEquiv)).trans finSumFinEquiv

def read (T : Tests l m k) (x : Assignment m) (i : Fin l) : Assignment k :=
  fun j => x (T.address i j)
def violations (T : Tests l m k) (x : Assignment m) :=
  Finset.univ.filter (fun i => T.accepts i (read T x i) ≠ true)

def literal (T : Tests l m k) (b : Block l k) (r : Row k) (a : Fin 3) :
    Fin (vars l m k) × Bit :=
  match r with
  | .inl h =>
    if h = 0 ∨ T.accepts b.1 b.2 then (wire (.inr (b,0)),1)
    else (wire (.inr (b,Fin.last k)),0)
  | .inr i =>
    if a = 0 then (wire (.inr (b,i.castSucc)),0)
    else if a = 1 then (wire (.inl (T.address b.1 i)),neg (b.2 i))
    else (wire (.inr (b,i.succ)),1)

def formula (T : Tests l m k) : Formula (l*factor k) (vars l m k) where
  var i := let r := number.symm i.1; (literal T r.1 r.2 i.2).1
  sign i := let r := number.symm i.1; (literal T r.1 r.2 i.2).2

def pass (T : Tests l m k) (y : Assignment (vars l m k)) (b : Block l k) (r : Row k) :=
  ∃ a, y (literal T b r a).1 = (literal T b r a).2

theorem true_iff (T : Tests l m k) (y : Assignment (vars l m k)) (b : Block l k) (r : Row k) :
    TrueAt (formula T) y (number (b,r)) ↔ pass T y b r := by
  simp [TrueAt,formula,pass]

end CubicHP.Constraint
