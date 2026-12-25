module

public import FccHP.ScanGeometry

/-! Collision tests alone also exclude the four forbidden step codes. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data} {i j k : ℕ}

theorem on (s : Steps w) (k : ℕ) : OnFCC (trace s k) := by
  induction k with
  | zero => simp [trace,OnFCC]
  | succ k ih =>
    rw [trace]
    split
    · rename_i h
      have e := parity (s ⟨k,h⟩)
      simp only [OnFCC,Prod.fst_add,Prod.snd_add] at *
      omega
    simpa

theorem valid_iff (s : Steps w) :
    Valid s ↔ ∀ i j : Idx w, i.val < j.val → trace s j.val ≠ trace s i.val := by
  refine ⟨fun h i j lt eq => (Nat.ne_of_lt lt) (congrArg Fin.val (h.2.1 i j eq.symm)),?_⟩
  intro p
  refine ⟨fun _ => on s _,?_,?_⟩
  · intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact False.elim (p i j lt e.symm)
    · exact Fin.ext eq
    exact False.elim (p j i gt e)
  intro i j e
  have ne := p i j (by omega)
  have b : i.val < w.length-1 := by omega
  rw [← e,trace,dite_eq_left b] at ne ⊢
  rcases step_or_zero (s ⟨i.val,b⟩) with d|z
  · exact adj_add d _
  exact False.elim (ne (by rw [z,add_zero]))

def distinct (n : ℕ) (a : Data) :=
  ∀ i j : Fin n, i.val < j.val → ¬same (counts a i.val (j.val-i.val))

instance (n : ℕ) (a : Data) : Decidable (distinct n a) := by unfold distinct; infer_instance

theorem distinct_iff (f : Bits (size w)) :
    distinct w.length (List.ofFn f) ↔ Valid (StepCode.parse w f) := by
  rw [valid_iff,distinct]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun h => ?_
  have e := displacement f i.val (j.val-i.val) (by omega)
  rw [Nat.add_sub_of_le h.le] at e
  rw [same_eq,e,sub_eq_zero]

end FccHP.Scan
