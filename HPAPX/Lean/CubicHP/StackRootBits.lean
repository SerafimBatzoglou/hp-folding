module

public import CubicHP.StackFirstVertex

/-! The full variable-width root symbol, with the first endpoint number written low bit first. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open Computability NPComplete.CookLevin CubicHP.Code
variable {U R : Type} {k : U → R} {x : U → Tape} {r g i : U → ℕ}

variable {d : U → Graphs.Data} {e : ∀ u, Fin (d u).n}

theorem vector {w : U → ℕ} {v : ∀ u, Fin (w u) → Bool} (a : Count k x w)
    (p : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ t, Fin (w (f t))),
      Fast (fun t => k (f t)) z (fun t => x (f t)) →
      Count (fun t => k (f t)) z (fun t => (j t).val) →
      Fast (fun t => k (f t)) z (fun t => [v (f t) (j t)])) :
    Fast k x (fun u => List.ofFn (v u)) := by
  apply (Table.ofFn (y := fun u j => [v u j]) a p).joined.congr
  intro u
  have b (s : Tape) : (s.map fun b => [b]).flatten = s := by
    induction s <;> simp_all only [List.map_nil,List.flatten_nil,List.map_cons,
      List.flatten_cons,List.singleton_append]
  simpa only [List.map_ofFn,Function.comp_def] using b (List.ofFn (v u))

theorem bitAt {n : U → ℕ} (a : Count k x n) (b : Count k x i) :
    Fast k x (fun u => [(n u).testBit (i u)]) := by
  have two := Count.const k x 2
  have h : ∀ _ : U, 0 < 2 := fun _ => by decide
  apply (((a.quotPower two b h).modulo two h).eq (.const _ _ 1)).congr
  intro u
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem root (a : Graphs.Emits k x d) (b : Count k x (fun u => (e u).val))
    (s : Option Side) (v : Bool) (c : Count k x r) :
    Fast k x (fun u => List.ofFn ((d u).edges.label (r u) ((d u).edges.endpoint s (e u) v))) := by
  have n := number a (e := e) b s v
  have z := scaleAt c a.len (heightCount c a.len) (fun _ => le_rfl)
  apply vector (z.pow 4)
  intro W f y j src idx
  exact bitAt (src.trans (n.pull f)) idx

end CubicHP.Machine.Stack.Coding
