module

public import CubicHP.Alphabet

/-! Use one Boolean test per original test, preserving each failure
    exactly even for invalid encodings of auxiliary symbols. -/
@[expose] public section
namespace CubicHP.Alphabet
open Clause Constraint
variable {l t m k s : ℕ}

variable (T : Queries l t m k s)
def addr (p : Address t m) (j : Fin (s+1)) : Fin (size t m s) :=
  p.elim (designated m s) (fun i => wire (t := t) (.inr (i,j)))

def unpack (p : Address t m) (b : Assignment (s+1)) : Symbol s :=
  p.elim (fun _ => .inl (b 0)) (fun _ => .inr (symbol b))

def binary : Tests l (size t m s) (width k s) where
  address i r :=
    let p : Fin k × Fin (s+1) := finProdFinEquiv.symm r
    addr (T.address i p.1) p.2
  accepts i b := T.accepts i fun a =>
    unpack (T.address i a) fun j => b (finProdFinEquiv (a,j))

variable (b : Assignment (size t m s))

theorem unpack_read (p : Address t m) :
    unpack p (fun j => b (addr p j)) =
      readCell (b ∘ designated m s) (aux b) p := by
  cases p <;> rfl

theorem accept_read (i : Fin l) :
    (binary T).accepts i (read (binary T) b i) =
    atRow T (b ∘ designated m s) (aux b) i := by
  simp only [binary,Constraint.read,atRow,Equiv.symm_apply_apply]
  apply congrArg (T.accepts i)
  funext a
  exact unpack_read b _

theorem failed_eq : violations (binary T) b = failed T (b ∘ designated m s) (aux b) := by
  ext i
  simp [failed,violations,accept_read]

theorem converted {accept : Assignment t → Prop} {R : ℕ} (h : TestsFor T accept R) :
    Tester (binary T) (designated m s) accept R := by
  refine ⟨h.positive,?_,?_,?_⟩
  · intro i j e
    exact Sum.inl.inj (wire.injective e)
  · intro x hx
    obtain ⟨z,ok⟩ := h.complete x hx
    refine ⟨pack x z,pack_inputs _ _,fun i => ?_⟩
    rw [accept_read,pack_inputs,pack_aux]
    exact ok i
  · intro yes y
    rw [failed_eq]
    exact h.sound yes _ _

end CubicHP.Alphabet
