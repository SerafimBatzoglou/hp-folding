module

public import CubicHP.StackTowerShiftJobs

/-! Both multiplication and division by the distinguished element in variable bit width. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

theorem shiftFast (n : Count k x d) (a : Fast k x y)
    (e : ∀ u, (y u).length = 2^d u) :
    Fast k x (fun u => shift (d u) (y u)) :=
  by
    have w : Count k x (fun u => 2^d u) := (Count.len a).congr e
    exact Quad.compute shiftPrograms (a := fun u => ⟨d u,y u,e u⟩) n w a

theorem unshiftFast (n : Count k x d) (a : Fast k x y)
    (e : ∀ u, (y u).length = 2^d u) :
    Fast k x (fun u => unshift (d u) (y u)) := by
  apply n.pos.branch
  · let W := {u // decide (0 < d u) = true}
    have p (w : W) : 0 < d w.val := of_decide_eq_true w.property
    have eq (w : W) : (y w.val).length = 2^(d w.val-1+1) := by rw [Nat.sub_add_cancel (p w),e]
    have t := n.pred.pull (Subtype.val : W → U)
    obtain ⟨l,r⟩ := halve (a.pull Subtype.val) t eq
    have q := shiftFast t l (fun w => (lengths (eq w)).1)
    have v := addFast r q (fun w => (lengths (eq w)).2.trans
      (shift_len _ _ (lengths (eq w)).1).symm)
    apply (v.append l).congr
    intro w
    conv => rhs; rw [← Nat.sub_add_cancel (p w),unshift]
  · apply (a.pull Subtype.val).congr
    intro w
    rw [Nat.eq_zero_of_not_pos (of_decide_eq_false w.property),unshift]

end CubicHP.Machine.Stack.BinaryTower
