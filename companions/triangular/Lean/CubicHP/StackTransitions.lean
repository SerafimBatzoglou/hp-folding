module

public import CubicHP.StackExpr

/-! Generate the exact rows for the outputs of any one TM0 transition key. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open Wires Turing
variable {M : Computer} (E : Enumeration M) (p : Rates) {n m : U → ℕ}
  (a : Count k x n) (b : Count k x m)

def source (p : Rates) (n m : U → ℕ) (u : U) :=
  number E (n := n u+1) p (m u)

include a b

theorem anchor_number : Count k x (fun u => source E p n m u (anchor M _)) :=
  address E p a.succ b (fun _ => head _) a.succ none

theorem enabled_gate (key : Key M) :
    Built k x (source E p n m) (fun _ => enabled M _ key) := by
  apply Built.both
  · apply Built.var
    exact state E p key.1 b
  · apply Built.var
    exact address E p a.succ b (fun _ => head _) a.succ key.2

theorem out_state (key : Key M) (q : ↥M.S) :
    Built k x (source E p n m) (fun _ => Sim.output M key (.inl q)) := by
  simp only [Sim.output]
  apply Built.lit
  exact anchor_number E p a b

theorem out_cell (key : Key M) (j : ∀ u, Cell (n u))
    (i : Count k x (fun u => (j u).val)) (s : Symbol) :
    Built k x (source E p n m) (fun u => Sim.output M key (.inr (j u,s))) := by
  have mid : Built k x (source E p n m)
      (fun u => Expr.var (.inr (middle (j u),s))) := by
    apply Built.var
    exact address E p a.succ b (fun u => middle (j u)) i.succ s
  simp only [Sim.output]
  cases M.M key.1.val key.2 with
  | none => exact mid
  | some act =>
    obtain ⟨q,(_|_)⟩ := act
    · rename_i d
      cases d with
      | left =>
        apply Built.var
        exact address E p a.succ b (fun u => Sim.left (j u)) i s
      | right =>
        apply Built.var
        exact address E p a.succ b (fun u => Sim.right (j u)) i.succ.succ s
    · refine Built.cond ?_ ?_ mid
      · apply ((a.le i).andBits (i.le a)).congr
        intro u
        apply congrArg (fun z => [z])
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        unfold offset
        omega
      · apply Built.lit
        exact anchor_number E p a b

end CubicHP.Machine.Stack.Pins
