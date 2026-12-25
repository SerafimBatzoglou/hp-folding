module
public import TriAPX.VerifierTime

/-! Serialize the actual sorted formulas, without auxiliary addresses
or an externally supplied table of clause tests. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack NPComplete.CookLevin

def literal {v : ℕ} (a : Literal v) := pairBits (unary a.index.val) [a.positive]

def row {v : ℕ} (c : Clause v) :=
  pairBits (literal c.first) (pairBits (literal c.second) (literal c.third))

def formula {v n : ℕ} (F : Formula v n) :=
  pairBits (unary v) (tableBits (List.ofFn fun i => row (F i)))

def Ready {U R : Type} (k : U → R) (x : U → Tape) {v n : U → ℕ}
    (F : ∀ u, Formula (v u) (n u)) :=
  Fast k x (fun u => formula (F u))

variable {U R : Type} {k : U → R} {x : U → Tape} {v n : U → ℕ}
  {F : ∀ u, Formula (v u) (n u)}

theorem Ready.vars (h : Ready k x F) : Count k x v := Fast.first h

theorem Ready.rows (h : Ready k x F) :
    Table k x (fun u => List.ofFn fun i => row (F u i)) := Fast.second h

theorem Ready.len (h : Ready k x F) : Count k x n := h.rows.ofFn_len

theorem Ready.get (h : Ready k x F) (i : ∀ u, Fin (n u))
    (idx : Count k x (fun u => (i u).val)) :
    Fast k x (fun u => row (F u (i u))) := h.rows.get i idx

theorem Ready.make (vars : Count k x v) (len : Count k x n)
    (get : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Fast (fun w => k (f w)) z (fun w => row (F (f w) (j w)))) :
    Ready k x F := Fast.pair vars (Table.ofFn len get)

end TriAPX.Program
