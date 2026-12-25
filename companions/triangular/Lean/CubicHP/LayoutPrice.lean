module

public import CubicHP.LayoutPosition
public import CubicHP.LayoutWindow

/-! Exact gate costs for states, ordinary cells and the single head position. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Sim Turing
variable {M : Computer} (E : Enumeration M) {n : ℕ}

def writes (M : Computer) (a : Key M) : ℕ :=
  match M.M a.1.val a.2 with
  | some (_,.write _) => 1
  | _ => 0

def plain := 1+E.keys.length*3
def state := 1+E.keys.length*4
def extra := (E.keys.map (writes M)).sum

theorem initial_price {m : ℕ} (x : Fin m) (p : Pattern m) (w : Pin M n) :
    (initial M x p w).cost = 1 := by
  rcases w with q|⟨i,s⟩
  · rfl
  rw [initial]
  split <;> rfl

theorem state_price (q : ↥M.S) :
    (E.next (n := n) (.inl q)).cost = state E := by
  unfold Enumeration.next state
  induction E.keys with
  | nil => rfl
  | cons a l ih =>
    rw [Expr.any,Expr.either,Expr.cost,ih,List.length_cons,Nat.succ_mul l.length]
    change 3 + _ + 1 = _
    omega

theorem cell_price (i : Cell n) (s : Symbol) :
    (E.next (.inr (i,s))).cost =
      plain E + if i.val = n then extra E else 0 := by
  have c (a : Key M) : (output M a (.inr (i,s))).cost =
      if i.val = n then writes M a else 0 := by
    have e : offset i = 0 ↔ i.val = n := by unfold offset; omega
    rw [output,writes]
    cases h : M.M a.1.val a.2 with
    | none => simp [Expr.cost]
    | some st =>
      obtain ⟨q,(_|_)⟩ := st
      · rename_i d
        cases d <;> simp [Expr.cost]
      · by_cases z : i.val = n <;> simp [e,z,Expr.lit,Expr.cost]
  unfold Enumeration.next plain extra
  induction E.keys with
  | nil => simp [Expr.any,Expr.lit,Expr.cost]
  | cons a l ih =>
    rw [Expr.any,Expr.either,Expr.cost,ih,Expr.both,Expr.cost,c,
      List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul l.length]
    change 1 + _ + 1 + _ + 1 = _
    split <;> omega

end CubicHP.Wires.Layout
