module

public import CubicHP.StackSetBits

/-! Finite sets of AC, AB, BC indices in the order used by Graph.Packing. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Graphs

open Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}
    {g : U → ℕ} {p : ∀ u, Finset (EdgeTriple (g u))} {e : ∀ u, EdgeTriple (g u)}

def order (n : ℕ) : Numbering (EdgeTriple n) :=
  (Numbering.fin n).pair ((Numbering.fin n).pair (Numbering.fin n))

def triangles {n : ℕ} (s : Finset (EdgeTriple n)) := setBits (order n) s

theorem index (len : Count k x g) (a : Count k x (fun u => (e u).1.val))
    (b : Count k x (fun u => (e u).2.1.val)) (c : Count k x (fun u => (e u).2.2.val)) :
    Count k x (Games.atIndex (fun u => order (g u)) e) :=
  (c.add (len.mul b)).add ((len.mul len).mul a)

theorem split (len : Count k x g)
    (i : Count k x (Games.atIndex (fun u => order (g u)) e)) :
    Count k x (fun u => (e u).1.val) ∧ Count k x (fun u => (e u).2.1.val) ∧
      Count k x (fun u => (e u).2.2.val) := by
  let tail := fun u => finProdFinEquiv (e u).2
  obtain ⟨a,b⟩ := Count.split_pair (i := fun u => finProdFinEquiv ((e u).1,tail u))
    i (len.mul len)
  simp only [Equiv.symm_apply_apply] at a b
  have c := Count.split_pair (i := tail) b len
  simp only [tail,Equiv.symm_apply_apply] at c
  exact ⟨a,c⟩

theorem member (len : Count k x g) (m : Fast k x (fun u => triangles (p u)))
    (a : Count k x (fun u => (e u).1.val))
    (b : Count k x (fun u => (e u).2.1.val)) (c : Count k x (fun u => (e u).2.2.val)) :
    Fast k x (fun u => [decide (e u ∈ p u)]) :=
  Fast.memberOf (v := fun u => order (g u)) (e := e) (s := p) m (index (e := e) len a b c)

end CubicHP.Machine.Stack.Graphs
