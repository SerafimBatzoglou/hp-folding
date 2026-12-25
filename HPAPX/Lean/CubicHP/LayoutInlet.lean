module

public import CubicHP.StackNext

/-! Exact three-way classification of an initial tape gate, with the source delimiter and prefix truncation. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open Wires BinarySource NPComplete.CookLevin
def atom (m d : ℕ) (op : Layout.Op) : Block := ⟨[⟨d,d,op⟩],m⟩

def fixed (m n : ℕ) (s v : Symbol) :=
  atom m (bits n-1) (fun _ _ => flag (v = s))

def inlet (m n j w i : ℕ) (a : Tape) (s : Symbol) : Block :=
  let b := i-w
  let d := b-a.length
  if i < w then fixed m n s none
  else if b < a.length then fixed m n s (some (a[b]?.getD false))
  else if d < j then atom m (bits n-(d+1)) (fun v _ => flag (some (finTwoEquiv v) = s))
  else fixed m n s none

theorem literal_atom {n : ℕ} (m : ℕ) (s v : Symbol) :
    expr (Expr.lit (Hardware.start n) (flag (v=s))) m Wires.Layout.slot =
      fixed m n s v := rfl

theorem inlet_eq (M : Computer) {n w : ℕ} (m : ℕ) (a : Tape) (j : Fin (n+1))
    (i : Cell w) (s : Symbol) :
    expr (initial M (Hardware.start n) (tape a j) (.inr (i,s))) m Wires.Layout.slot =
      inlet m n j.val w i.val (pairBits a []) s := by
  rw [initial]
  by_cases e : i.val < w
  · have neg : offset i = Int.negSucc (w - i.val - 1) := by
      rw [offset,Int.negSucc_eq]
      omega
    rw [neg,lookup]
    exact (literal_atom m s none).trans (by simp [inlet,e])
  have eq : offset i = Int.ofNat (i.val-w) := by
    exact (Int.ofNat_sub (Nat.le_of_not_gt e)).symm
  rw [eq,lookup,tape,inlet,ite_eq_right e]
  by_cases b : i.val-w < (pairBits a []).length
  · rw [List.getElem?_append_left (by simpa using b),List.getElem?_map,
        List.getElem?_eq_getElem b,ite_eq_left b]
    rfl
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt b),
        List.length_map,List.getElem?_take,ite_eq_right b]
    by_cases d : i.val-w-(pairBits a []).length < j.val
    · have h : i.val-w-(pairBits a []).length < n := by omega
      rw [ite_eq_left d,ite_eq_left d,List.getElem?_ofFn,dite_eq_left h]
      rfl
    · rw [ite_eq_right d,ite_eq_right d]
      rfl

end CubicHP.Machine.Stack.Pins
