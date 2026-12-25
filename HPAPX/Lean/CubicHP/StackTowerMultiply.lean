module

public import CubicHP.StackTowerOperands

/-! A polynomial-time multiplication program at every binary tower depth. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

theorem productPrograms : Quad.Programs productJobs where
  down {_ _ k x} a p n v t := by
    change ∀ u, 0 < (a u).depth at p
    change Count _ _ (fun u => (a u).depth) at n
    change Fast _ _ (fun u => pairBits (a u).a (a u).b) at v
    obtain ⟨l,r⟩ := halve v.first n.pred (fun u => (Operands.sizes (p u)).1)
    obtain ⟨s,q⟩ := halve v.second n.pred (fun u => (Operands.sizes (p u)).2)
    have m : Fast k x (fun u => leftPart ((a u).depth-1) (a u).a t) := by
      by_cases h : t.val < 2
      · exact l.congr fun _ => (ite_eq_left h).symm
      · exact r.congr fun _ => (ite_eq_right h).symm
    have z : Fast k x (fun u => rightPart ((a u).depth-1) (a u).b t) := by
      by_cases h : t.val % 2 = 0
      · exact s.congr fun _ => (ite_eq_left h).symm
      · exact q.congr fun _ => (ite_eq_right h).symm
    apply (m.pair z).congr
    intro u
    change _ = ((a u).next t).input
    rw [Operands.next,dite_eq_left (p u)]
    rfl
  leaf a p v := by
    change ∀ u, (a u).depth = 0 at p
    change Fast _ _ (fun u => pairBits (a u).a (a u).b) at v
    apply (zipped (· && ·) v.first v.second
      (fun u => (a u).sa.trans (a u).sb.symm)).congr
    intro u
    change _ = times (a u).depth (a u).a (a u).b
    rw [p,times]
  up a p n _ h := by
    change ∀ u, 0 < (a u).depth at p
    change Count _ _ (fun u => (a u).depth) at n
    have len (u) (t : Fin 4) : ((a u).next t).out.length = 2^((a u).depth-1) := by
      rw [Operands.out_len,Operands.next_depth]
    exact (joinFast (w := fun u t => ((a u).next t).out) n.pred h len).congr
      fun u => (Operands.step (p u)).symm

theorem multiply (n : Count k x d) (a : Fast k x y) (b : Fast k x z)
    (e : ∀ u, (y u).length = 2^d u) (f : ∀ u, (z u).length = 2^d u) :
    Fast k x (fun u => times (d u) (y u) (z u)) := by
  have w : Count k x (fun u => 2^d u) := (Count.len a).congr e
  exact Quad.compute productPrograms (a := fun u => ⟨d u,y u,z u,e u,f u⟩) n w (a.pair b)

end CubicHP.Machine.Stack.BinaryTower
