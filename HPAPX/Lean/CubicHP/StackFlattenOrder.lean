module

public import CubicHP.StackParentBits

/-! Identify the product equivalence with consecutive little-endian blocks, then zero padding. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open Tower
theorem castFn {n m : ℕ} (e : n = m) (f : Fin m → Bool) :
    List.ofFn f = List.ofFn (fun j : Fin n => f (finCongr e j)) := by
  subst m
  rfl

theorem flatAt (i k : ℕ) (z : (ground i).E) (y : Fin k → (ground i).E)
    (b : Fin (k+1)) (a : Fin (2^i)) (le : b.val * 2^i + a.val < (k+1)*2^i) :
    flatten (labeling i) (z,y) (finCongr (Nat.mul_comm (k+1) (2^i)) ⟨_,le⟩) =
      finTwoEquiv (labeling i (Fin.cons (α := fun _ => (ground i).E) z y b) a) := by
  have p : (⟨_,le⟩ : Fin ((k+1)*2^i)) = finProdFinEquiv (b,a) := by
    apply Fin.ext
    rw [finProdFinEquiv_apply_val]
    exact (Nat.add_comm _ _).trans (congrArg (a.val + ·) (Nat.mul_comm _ _))
  rw [p]
  simp only [flatten,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.trans_apply,
    Equiv.refl_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  rfl

theorem flatOrder (i k : ℕ) (z : (ground i).E) (y : Fin k → (ground i).E) :
    List.ofFn (flatten (labeling i) (z,y)) =
      groundBits i z ++ (List.ofFn fun j => groundBits i (y j)).flatten := by
  rw [castFn (Nat.mul_comm (k+1) (2^i)),List.ofFn_mul]
  simp only [flatAt,← ground_order]
  rw [List.ofFn_succ,List.flatten_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem padOrder {u w : ℕ} (e : u ≤ w) (f : Fin u → Bool) :
    List.ofFn (pad e f) = List.ofFn f ++ List.replicate (w-u) false := by
  apply List.ext_getElem
  · simp
    omega
  intro i hi hj
  rw [List.getElem_ofFn,pad]
  split
  · rw [List.getElem_append_left (by simp_all),List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp_all),List.getElem_replicate]

end CubicHP.Machine.Stack.BinaryTower
