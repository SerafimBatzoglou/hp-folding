module

public import CubicHP.StackFormNode

/-! Compute the homogeneous expression at arbitrary binary ground and extension depths. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

variable {i j : U → ℕ}

theorem formPrograms : Quad.Programs formJobs where
  down {_ _ k x} a p n v t := by
    change ∀ u, 0 < (a u).depth at p
    change Count _ _ (fun u => (a u).depth) at n
    change Fast _ _ (fun u => (a u).input) at v
    have b : Count k x (fun u => (a u).base) := v.first
    obtain ⟨l,h⟩ := halvesFast b n.pred v.second.first (fun u => Call.before (p u))
    have c : Fast k x (fun u => (a u).coeff t) := by
      by_cases e : t.val < 2
      · exact l.congr fun _ => (ite_eq_left e).symm
      · exact h.congr fun _ => (ite_eq_right e).symm
    obtain ⟨r,s⟩ := nextFast b v.second.second.first v.second.second.second
      (fun u => (a u).left) (fun u => (a u).right)
    apply (v.first.pair (c.pair (r.pair s))).congr
    intro u
    change _ = ((a u).child t).input
    rw [Call.child,dite_eq_left (p u)]
    rfl
  leaf a p v := by
    change ∀ u, (a u).depth = 0 at p
    change Fast _ _ (fun u => (a u).input) at v
    apply v.second.first.congr
    intro u
    change _ = (a u).out
    rw [Call.out,p,form]
  up {_ _ k x} a p _ v h := by
    change ∀ u, 0 < (a u).depth at p
    change Fast _ _ (fun u => (a u).input) at v
    have b : Count k x (fun u => (a u).base) := v.first
    have l (t : Fin 4) (u) : ((a u).child t).out.length = 2^(a u).base := by
      rw [Call.out_size,Call.child_base]
    have z := combineFast b v.second.second.first v.second.second.second (h 0) (h 2)
      (fun u => (a u).left) (fun u => (a u).right) (l 0) (l 2)
    exact z.congr fun u => (Call.up (p u)).symm

theorem formFast {r s : U → Tape}
    (m : Count k x i) (n : Count k x j) (w : Fast k x z) (l : Fast k x r) (h : Fast k x s)
    (e : ∀ u, (z u).length = 2^(i u+j u))
    (p : ∀ u, (r u).length = 2^i u) (q : ∀ u, (s u).length = 2^i u) :
    Fast k x (fun u => form (i u) (j u) (z u) (r u) (s u)) := by
  have c := n.pow2 (Coding.within w.size (fun u => by
    rw [e]; exact Nat.pow_le_pow_right (by decide) (by omega)))
  have input := Fast.pair m (w.pair (l.pair h))
  exact Quad.compute formPrograms
    (a := fun u => ⟨i u,j u,z u,r u,s u,e u,p u,q u⟩) n c
    input

end CubicHP.Machine.Stack.BinaryTower
