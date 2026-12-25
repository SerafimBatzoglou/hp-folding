module

public import CubicHP.StackSocket

/-! The full padded occurrence permutation in both directions, including the identity on padding. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Sockets

open Amplify Normalize Positions
variable {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem} {n : U → ℕ}
    (b : ∀ u, (p u).rows ≤ n u) {q : ∀ u, Fin (n u)} {e : ∀ u, Fin (n u) × Socket ports}

def graph (P : Problem) {N : ℕ} (h : P.rows ≤ N) :=
  Normalize.forward P h route (Mix.routing_inj Mix.graphs (by decide +kernel))

theorem apply_at (h : Supplies k x p) (i : Count k x (fun u => (q u).val))
    (a : Socket ports) :
    Count k x (address (sockets ports) n (fun u => (graph (p u) (b u)).move (q u,a))) := by
  let v := fun u => (q u,a)
  change Count k x (address (sockets ports) n
    (fun u => Normalize.pad (layout (p u)) route (b u) (v u)))
  apply Fast.branch (Pins.less i h.rows)
  · let V := {u : U // decide ((q u).val < (p u).rows) = true}
    have lt (w : V) : (q w.val).val < (p w.val).rows := of_decide_eq_true w.property
    let o := fun w : V => ((⟨(q w.val).val,lt w⟩ : Fin (p w.val).rows),a.1)
    have t : Count (fun w : V => k w.val) (fun w => x w.val)
        (Games.atIndex (fun w => Positions.slots (p w.val)) o) :=
      (Count.const _ _ a.1.val).add ((Count.const _ _ 3).mul (i.pull Subtype.val))
    have g : Supplies _ _ (fun w : V => p w.val) := Fast.pull h Subtype.val
    obtain ⟨l,r⟩ := Positions.move (o := o) g t a.2
    let z := fun w : V => liftPos (b w.val)
      (Normalize.port (layout (p w.val)) route (o w) a.2)
    apply Fast.congr (pack (e := z) (sockets ports) l r)
    intro w
    dsimp only [address,Games.atIndex,Normalize.pad,v]
    rw [dite_eq_left (lt w)]
  · apply Fast.congr (Fast.pull (pack (e := v) (sockets ports) i (Selects.const k x a)) Subtype.val)
    intro w
    dsimp only [address,Games.atIndex,Normalize.pad,v]
    rw [dite_eq_right (of_decide_eq_false w.property)]

theorem move (h : Supplies k x p) (t : Count k x (address (sockets ports) n e)) :
    Count k x (address (sockets ports) n (fun u => (graph (p u) (b u)).move (e u))) := by
  obtain ⟨i,s⟩ := split (e := e) (sockets ports) t
  exact s (fun u a => unary (address (sockets ports) n
    (fun v => (graph (p v) (b v)).move ((e v).1,a)) u))
    (apply_at b (q := fun u => (e u).1) h i)

theorem reverse (h : Supplies k x p) (len : Count k x n)
    (t : Count k x (address (sockets ports) n e)) :
    Count k x (address (sockets ports) n (fun u => (graph (p u) (b u)).move.symm (e u))) := by
  apply inverse (sockets ports) (fun u => (graph (p u) (b u)).move) len t
  intro V f z j src idx
  exact move (fun v => b (f v)) (e := j) (src.trans (Fast.pull h f)) idx

end CubicHP.Machine.Stack.Sockets
