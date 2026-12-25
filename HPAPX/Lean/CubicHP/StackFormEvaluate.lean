module

public import CubicHP.StackFormMachine

/-! Evaluate at arbitrary port elements, with the second homogeneous argument fixed to field one. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

variable {i j : U → ℕ}

open Tower

theorem blank {n : U → ℕ} (a : Count k x n) :
    Fast k x (fun u => List.replicate (n u) false) :=
  (Fast.map a (fun _ => false)).congr (fun u => by simp [unary])

theorem constants (w : Count k x (fun u => 2^i u)) :
    Fast k x (fun u => groundBits (i u) 0) ∧ Fast k x (fun u => groundBits (i u) 1) := by
  refine ⟨(blank w).congr (fun u => (ground_law (i u)).zero.symm),?_⟩
  exact ((Fast.const _ _ [true]).append (blank w.pred)).congr
    fun u => (ground_law (i u)).one.symm

theorem evaluateFast {v : ∀ u, (extChart (i u) (j u)).E} {r : ∀ u, (ground (i u)).E}
    (m : Count k x i) (n : Count k x j)
    (c : Fast k x (fun u => extBits (i u) (j u) (v u)))
    (a : Fast k x (fun u => groundBits (i u) (r u))) :
    Fast k x (fun u => groundBits (i u) ((extChart (i u) (j u)).evaluate (v u) (r u))) := by
  have len (u) := (ground_law (i u)).size (r u)
  have h := (constants (i := i) ((Count.len a).congr len)).2
  apply (formFast m n c a h (fun u => (extension_law (i u) (j u)).size (v u))
    len (fun u => (ground_law (i u)).size 1)).congr
  intro u
  exact (evalBits _ _ (v u) (r u) 1).symm

end CubicHP.Machine.Stack.BinaryTower
