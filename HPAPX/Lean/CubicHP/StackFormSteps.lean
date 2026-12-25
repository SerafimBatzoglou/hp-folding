module

public import CubicHP.StackFormLaw

/-! Uniform programs for the shared quadratic arguments, coefficient halves and weighted sum. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

variable {i j : U → ℕ}

variable {r s a b : U → Tape}

theorem nextFast (n : Count k x i) (l : Fast k x r) (h : Fast k x s)
    (p : ∀ u, (r u).length = 2^i u) (q : ∀ u, (s u).length = 2^i u) :
    Fast k x (fun u => nextR (i u) (r u) (s u)) ∧
    Fast k x (fun u => nextS (i u) (r u) (s u)) :=
  ⟨addFast (squareOp.call n l p) (squareOp.call n h q)
    (fun u => (squareOp.len _ _ (p u)).trans (squareOp.len _ _ (q u)).symm),
    multiply n l h p q⟩

theorem combineFast (n : Count k x i) (l : Fast k x r) (h : Fast k x s)
    (m : Fast k x a) (v : Fast k x b)
    (p : ∀ u, (r u).length = 2^i u) (q : ∀ u, (s u).length = 2^i u)
    (e : ∀ u, (a u).length = 2^i u) (f : ∀ u, (b u).length = 2^i u) :
    Fast k x (fun u => combine (i u) (r u) (s u) (a u) (b u)) :=
  addFast (multiply n h m q e) (multiply n l v p f)
    (fun u => (times_len _ _ _ (q u) (e u)).trans (times_len _ _ _ (p u) (f u)).symm)

theorem halvesFast (n : Count k x i) (m : Count k x j) (w : Fast k x z)
    (e : ∀ u, (z u).length = 2^(i u+(j u+1))) :
    Fast k x (fun u => lo (i u+j u) (adjustBits (i u) (j u) (z u))) ∧
    Fast k x (fun u => hi (i u+j u) (adjustBits (i u) (j u) (z u))) := by
  have b := m.pow2 (Coding.within w.size (fun u => by
    rw [e]; exact Nat.pow_le_pow_right (by decide) (by omega)))
  have t := inverseOp.repeatFast (n.add m.succ) b.pred w e
  exact halve t (n.add m) (fun u => inverseOp.size _ _ (e u) _)

end CubicHP.Machine.Stack.BinaryTower
