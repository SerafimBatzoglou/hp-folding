module

public import CubicHP.HeadWindow

/-! Select the unique enabled transition and compute every next wire, including halted and blank cases. -/
@[expose] public section
namespace CubicHP.Sim

open Turing Wires Clause
variable (M : Computer) {n : ℕ}

theorem update (k : Key M) (c : Config M) (w : Pin M n)
    (active : (enabled M (n+1) k).eval (window M (n+1) c) = 1) :
    (output M k w).eval (window M (n+1) c) = window M n (tick M c) w := by
  obtain ⟨q,t⟩ := c
  obtain ⟨a,b⟩ := (at_key M _ _ _).mp active
  change q = k.1.val at a
  change t.head = k.2 at b
  subst q
  rcases w with w | ⟨i,s⟩
  · cases e : M.M k.1.val k.2 <;> simp [output,tick,TM0.step,b,e,window,Expr.lit,Expr.eval]
  cases e : M.M k.1.val k.2 with
  | none => simp [output,tick,TM0.step,b,e,window,Expr.eval]
  | some u =>
    obtain ⟨r,(_|_)⟩ := u
    · rename_i dir
      cases dir <;> simp [output,tick,TM0.step,b,e,window,Expr.eval,Tape.move_left_nth,Tape.move_right_nth]
    · by_cases zero : offset i = 0 <;>
        simp [output,tick,TM0.step,b,e,window,Expr.lit,Expr.eval,Tape.write_nth,zero]
      rfl

/-- This finite list is fixed by the choice of machine. -/
structure Enumeration where
  states : List ↥M.S
  covers : ∀ q, q ∈ states

def symbols : List Symbol := [none,some false,some true]

theorem contains : ∀ x, x ∈ symbols := by decide
namespace Enumeration
variable {M} (E : Enumeration M)

def keys := E.states.product symbols
def pins (n : ℕ) : List (Pin M n) :=
  E.states.map Sum.inl ++ (List.finRange (2*n+1) ×ˢ symbols).map Sum.inr

theorem all_keys (k : Key M) : k ∈ E.keys := List.mem_product.mpr ⟨E.covers _,contains _⟩

theorem all_pins (w : Pin M n) : w ∈ E.pins n := by
  rcases w with q | ⟨i,s⟩ <;> simp [pins,E.covers,contains]

theorem pin_count (n : ℕ) : (E.pins n).length = E.states.length + (2*n+1)*3 := by
  unfold pins
  rw [List.length_append,List.length_map,List.length_map,List.length_product,List.length_finRange]
  rfl

def next (w : Pin M n) : Expr (Pin M (n+1)) :=
  Expr.any (anchor M _) (fun k => Expr.both (enabled M _ k) (output M k w)) E.keys

theorem next_cost (w : Pin M n) : (E.next w).cost ≤ 1 + E.keys.length * 4 := by
  apply Expr.cost_any _ _ _ 3
  intro k
  change 1 + (output M k w).cost + 1 ≤ 3
  have h := output_cost M k w
  omega

theorem advance (c : Config M) (ok : c.q ∈ M.S) (w : Pin M n) :
    (E.next w).eval (window M (n+1) c) = window M n (tick M c) w := by
  apply bit_ext
  rw [next,Expr.eval_any]
  constructor
  · rintro ⟨k,_,h⟩
    rw [Expr.both,Expr.eval,flag_iff] at h
    exact (update M k c w h.1).symm.trans h.2
  · intro a
    let k : Key M := (⟨c.q,ok⟩,c.Tape.head)
    have e := (at_key M (n+1) k c).mpr ⟨rfl,rfl⟩
    refine ⟨k,E.all_keys _,?_⟩
    rw [Expr.both,Expr.eval,flag_iff]
    exact ⟨e,(update M k c w e).trans a⟩
end Enumeration

end CubicHP.Sim
