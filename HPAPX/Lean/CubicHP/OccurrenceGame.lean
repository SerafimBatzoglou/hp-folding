module

public import CubicHP.MixingPorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Forward ports check the row predicate and equality of the chosen occurrences. -/
@[expose] public section
namespace CubicHP.Normalize

open Amplify Expansion Clause
variable (P : Problem) {d n : ℕ} (h : P.rows ≤ n)
  (f : ∀ k, Port k d → Port k d) (inj : ∀ k, Function.Injective (f k))

def layout : Formula P.rows P.vars where
  var o := P.data.address o.1 o.2
  sign _ := 0

def forward (inj : ∀ k, Function.Injective (f k)) : Directed (Fin n) (Socket d) Triple where
  move := permutation ((Numbering.fin n).pair (sockets d)) (pad (layout P) f h)
    (pad_inj _ _ _ inj)
  rel e p := if hv : e.1.val < P.rows then
    if P.data.accepts ⟨e.1.val,hv⟩ p.1 ∧ p.1 e.2.1 = p.2 (pad (layout P) f h e).2.1
    then 1 else 0 else 1

def faults (x : Fin n → Triple) :=
  Finset.univ.filter fun e =>
    (forward P h f inj).rel e (x e.1,x ((forward P h f inj).move e).1) ≠ 1

def row (x : Fin n → Triple) (i : Fin P.rows) := x (i.castLE h)
def copies (x : Fin n → Triple) : Assignment (P.rows*3) :=
  fun j => row P h x (Edges.index.symm j).1 (Edges.index.symm j).2

theorem bit_at (x : Fin n → Triple) (o : Occ P.rows) :
    copies P h x (Edges.index o) = row P h x o.1 o.2 := by simp [copies]

theorem correct_at (x : Fin n → Triple) (o : Occ P.rows) (a : Fin d) :
    liftPos h (o,a) ∉ faults P h f inj x ↔
    P.data.accepts o.1 (row P h x o.1) = true ∧
      copies P h x (Edges.index o) =
        copies P h x (Edges.index (target (Mix.destinations f) (layout P) o a)) := by
  simp only [faults,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,not_not,
    forward,permutation,Equiv.coe_fn_mk,pad_lift,bit_at]
  simp only [liftPos,Fin.val_castLE,o.1.isLt,↓reduceDIte]
  have bit (p : Prop) [Decidable p] : (if p then (1:LongCode.Bit) else 0) = 1 ↔ p := by
    split <;> simp_all only [zero_ne_one,iff_self]
  exact bit _

def put (x : P.State) (v : Fin n) : Triple :=
  if p : v.val < P.rows then Constraint.read P.data x ⟨v.val,p⟩ else 0

theorem valid_forward (x : P.State) (ok : P.accepts x) :
    (forward P h f inj).game.Valid (put P x) := by
  rintro ⟨v,i,a⟩
  by_cases e : v.val < P.rows
  · let o : Occ P.rows := (⟨v.val,e⟩,i)
    have ideal (k : Fin P.rows) : row P h (put P x) k = Constraint.read P.data x k := by
      simp [row,put,k.isLt]
    have agree (z : Occ P.rows) : copies P h (put P x) (Edges.index z) =
        x ((layout P).var z) := by rw [bit_at,ideal]; rfl
    have t := (correct_at P h f inj (put P x) o a).mpr
      ⟨by rw [ideal]; exact ok _,by rw [agree,agree]; exact congrArg x (owner _ _ _).symm⟩
    simp only [faults,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,not_not] at t
    exact t
  · simp [Directed.game,forward,e]

end CubicHP.Normalize
