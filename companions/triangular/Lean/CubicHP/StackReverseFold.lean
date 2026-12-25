module

public import CubicHP.StackProblemSize

/-! Run a bounded fold from a known last state back to index zero, with calls only at valid indices. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ} {s : U → ℕ → Tape}

abbrev Earlier (n : U → ℕ) := (u : U) × Fin (n u)

def Retreat (k : U → R) (x : U → Tape) (n : U → ℕ) (s : U → ℕ → Tape) :=
  Fast (fun v : Earlier n => k v.1)
    (fun v => pairBits (x v.1) (pairBits (unary v.2.val) (s v.1 (v.2.val+1))))
    (fun v => s v.1 v.2.val)

theorem Fast.reverseFold (count : Count k x n)
    (last : Fast k x (fun u => s u (n u))) (space : RangeBound k x n s)
    (prev : Retreat k x n s) : Fast k x (fun u => s u 0) := by
  let a := fun u i => s u (n u-i)
  have size : RangeBound k x n a := by
    intro r
    obtain ⟨P,b⟩ := space r
    exact ⟨P,fun u h _ _ => b u h _ (Nat.sub_le ..)⟩
  have step : Advance k x n a := by
    let d := fun v : Visit n => n v.1 - v.2.val
    have left := (count.atStep (s := a) n).sub (Advance.index k x n a)
    have now := Advance.state k x n a
    apply Fast.branch left.pos
    · let V := {v : Visit n // decide (0 < d v) = true}
      have pos (v : V) : 0 < d v.val := of_decide_eq_true v.property
      let f := fun v : V => (⟨v.val.1,⟨d v.val-1,by
        have := pos v
        unfold d at *
        omega⟩⟩ : Earlier n)
      have input := (Advance.source k x n a).pull (Subtype.val : V → Visit n)
      have i := left.pred.pull (Subtype.val : V → Visit n)
      have cur := now.pull (Subtype.val : V → Visit n)
      have call := Fast.pull prev f
      apply Fast.congr (Fast.trans (input.pair (Fast.pair i (cur.congr (z := fun v =>
        s (f v).1 ((f v).2.val+1)) (fun v => by
          change s v.val.1 (d v.val) = s v.val.1 (d v.val-1+1)
          rw [Nat.sub_add_cancel (pos v)])))) call)
      intro v
      exact congrArg (s v.val.1) (Nat.sub_sub ..)
    · apply (now.pull Subtype.val).congr
      intro v
      have z := of_decide_eq_false v.property
      apply congrArg (s v.val.1)
      omega
  have init : Fast k x (fun u => a u 0) := last
  apply (Fast.fold (a := a) count init size step).congr
  intro u
  simp [a]

end CubicHP.Machine.Stack
