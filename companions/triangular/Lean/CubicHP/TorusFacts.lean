module

public import CubicHP.Torus

/-! Exhaustive edge and triangle checks on the local gadget. -/
@[expose] public section
namespace CubicHP.Patch

def triangle (i j k : Fin 33) : Prop :=
  (ab j).1 = (ac i).1 ∧ (ab j).2 = (bc k).1 ∧ (bc k).2 = (ac i).2
instance (i j k : Fin 33) : Decidable (triangle i j k) := by unfold triangle; infer_instance

set_option maxHeartbeats 1800000 in
theorem classify : ∀ i j k : Fin 33, triangle i j k →
    (i.val < 27 ∧ j = i ∧ k = i) ∨ (j = vab i ∧ k = vbc i) := by decide

theorem active : ∀ i : Fin 33, triangle i (vab i) (vbc i) := by decide
theorem idle : ∀ i : Fin 33, i.val < 27 → triangle i i i := by decide

theorem permutations : ∀ i : Fin 33,
    viaab (vab i) = i ∧ vab (viaab i) = i ∧ viabc (vbc i) = i ∧ vbc (viabc i) = i := by
  decide

theorem edges : ∀ i j : Fin 33,
    (ac i = ac j → i = j) ∧ (ab i = ab j → i = j) ∧ (bc i = bc j → i = j) := by decide

def privateEnd (x : Fin 12 × Fin 12) := x.1.val < 6 ∨ x.2.val < 6
instance (x : Fin 12 × Fin 12) : Decidable (privateEnd x) := by unfold privateEnd; infer_instance

theorem internal : ∀ i : Fin 33, i.val < 27 →
    privateEnd (ac i) ∧ privateEnd (ab i) ∧ privateEnd (bc i) := by decide

def rim (a : Fin 6) : Fin 33 := ⟨27+a.val,by omega⟩
def boundary (a : Fin 6) : Fin 12 := ⟨6+a.val,by omega⟩
def flip (a : Fin 6) : Fin 6 := ⟨if a.val%2=0 then a.val+1 else a.val-1,by split <;> omega⟩

theorem on_rim : ∀ a : Fin 6,
    ab (rim a) = (boundary a,boundary a) ∧ bc (rim a) = (boundary a,boundary a) ∧
    ac (rim a) = (boundary a,boundary (flip a)) := by decide

theorem no_shared_face : ∀ i j k : Fin 33, triangle i j k →
    i.val < 27 ∨ j.val < 27 ∨ k.val < 27 := by
  intro i j k h
  rcases classify i j k h with q|⟨rfl,rfl⟩
  · exact .inl q.1
  · exact (show ∀ t : Fin 33, t.val < 27 ∨ (vab t).val < 27 ∨ (vbc t).val < 27 by decide) i

end CubicHP.Patch
