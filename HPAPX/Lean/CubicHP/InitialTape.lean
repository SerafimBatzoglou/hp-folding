module

public import CubicHP.WindowObserve

/-! An initial tape bit may be a hardwired constant or any circuit input wire. -/
@[expose] public section
namespace CubicHP.Sim

open Turing Wires Clause NPComplete.CookLevin

abbrev Source (m : ℕ) := Bool ⊕ Fin m
abbrev Pattern (m : ℕ) := List (Source m)

variable {m n : ℕ}

def bit (z : Assignment m) : Source m → Bool := Sum.elim id (fun i => finTwoEquiv (z i))
def fill (p : Pattern m) (z : Assignment m) := p.map (bit z)

def lookup (p : Pattern m) : ℤ → Option (Source m)
  | .ofNat k => p[k]?
  | .negSucc _ => none

theorem initial_symbol (p : Pattern m) (z : Assignment m) (i : ℤ) :
    (Tape.mk₁ (tapeSymbols (fill p z))).nth i = (lookup p i).map (bit z) := by
  cases i with
  | ofNat k =>
    rw [Tape.mk₁,Tape.mk₂,show Int.ofNat k = (k:ℤ) from rfl,Tape.mk'_nth_nat,ListBlank.nth_mk,List.getI_eq_getElem?_getD]
    simp only [lookup,tapeSymbols,fill,List.getElem?_map]
    cases p[k]? <;> rfl
  | negSucc k =>
    rw [Tape.mk₁,Tape.mk₂,Tape.nth,Tape.mk'_left,ListBlank.nth_mk]
    simp [lookup,List.getI_eq_getElem?_getD]
    rfl

variable (M : Computer) (start : Fin m) (p : Pattern m)

def initial : Pin M n → Expr (Fin m)
  | .inl q => Expr.lit start (flag (default = q.val))
  | .inr (i,s) =>
    match lookup p (offset i) with
    | none => Expr.lit start (flag (none = s))
    | some (.inl b) => Expr.lit start (flag (some b = s))
    | some (.inr j) => .gate (fun a _ => flag (some (finTwoEquiv a) = s)) (.var j) (.var j)

theorem initial_cost (w : Pin M n) : (initial M start p w).cost ≤ 1 := by
  rcases w with q|⟨i,s⟩
  · exact le_rfl
  rw [initial]
  split <;> exact le_rfl

theorem initial_eq (n : ℕ) (z : Assignment m) :
    (fun w : Pin M n => (initial M start p w).eval z) =
      window M n (TM0.init (tapeSymbols (fill p z))) := by
  funext w
  rcases w with q|⟨i,s⟩
  · rfl
  simp only [initial,window,TM0.init,initial_symbol]
  split <;> rename_i e <;> rw [e] <;> rfl

end CubicHP.Sim
