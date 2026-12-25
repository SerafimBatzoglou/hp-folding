module
public import TriAPX.Chart

/-! Canonical roots and size labels of alternating H blocks in an
explicit word. Roots preserve the backbone order of distinct blocks. -/
@[expose] public section
namespace TriAPX
open Finset

def backTwo {w : Word} (i : Idx w) : Idx w := ⟨i.val-2,by omega⟩

def root (w : Word) (i : Idx w) : Idx w :=
  if _h : 2 ≤ i.val ∧ backTwo i ∈ hs w then root w (backTwo i) else i
termination_by i.val
decreasing_by simp only [backTwo]; omega

def block (w : Word) (j : Idx w) : Finset (Idx w) :=
  (hs w).filter fun i => root w i = j

variable {w : Word} {i j : Idx w} {C : Finset Site}

theorem start_iff {i : Idx w} (h : i ∈ hs w) :
    i ∈ starts w ↔ ¬(2 ≤ i.val ∧ backTwo i ∈ hs w) := by
  rw [starts,mem_filter]
  constructor
  · rintro ⟨_,s⟩ ⟨a,b⟩
    exact s _ b (by simp only [backTwo]; omega)
  intro no
  refine ⟨h,?_⟩
  intro j hj e
  have a : backTwo i = j := Fin.ext (by simp only [backTwo]; omega)
  exact no ⟨by omega,a.symm ▸ hj⟩

theorem root_start (h : i ∈ starts w) : root w i = i := by
  rw [root, dite_eq_right ((start_iff (mem_filter.mp h).1).mp h)]

theorem root_step (h : i ∈ hs w) (a : i.val+2 = j.val) :
    root w j = root w i := by
  have e : backTwo j = i := Fin.ext (by simp only [backTwo]; omega)
  have ht : 2 ≤ j.val ∧ backTwo j ∈ hs w := ⟨by omega, e.symm ▸ h⟩
  rw [root, dite_eq_left ht,e]

theorem root_spec {j : Idx w} (h : j ∈ hs w) :
    root w j ∈ starts w ∧ (root w j).val ≤ j.val := by
  by_cases s : j ∈ starts w
  · rw [root_start s]
    exact ⟨s,le_rfl⟩
  obtain ⟨a,b⟩ := not_not.mp (mt (start_iff h).mpr s)
  have e : (backTwo j).val+2 = j.val := by simp only [backTwo]; omega
  rw [root_step b e]
  have ih := root_spec b
  exact ⟨ih.1,by omega⟩
termination_by j.val
decreasing_by omega

theorem root_mono {j : Idx w} (cap : Isolated w) (hi : i ∈ hs w) (hj : j ∈ hs w) (le : i.val ≤ j.val) :
    (root w i).val ≤ (root w j).val := by
  by_cases s : j ∈ starts w
  · rw [root_start s]
    exact (root_spec hi).2.trans le
  by_cases eq : i = j
  · rw [eq]
  obtain ⟨a,b⟩ := not_not.mp (mt (start_iff hj).mpr s)
  have e : (backTwo j).val+2 = j.val := by simp only [backTwo]; omega
  have sep := cap.sep i hi j hj
  rw [root_step b e]
  have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
  have lt : i.val ≤ (backTwo j).val := by omega
  exact root_mono cap hi b lt
termination_by j.val
decreasing_by omega

theorem index_order (cap : Isolated w) (hi : i ∈ hs w) (hj : j ∈ hs w)
    (lt : (root w i).val < (root w j).val) : i.val < j.val := by
  by_contra h
  exact (not_le.mpr lt) (root_mono cap hj hi (by omega))

theorem Fold.Whole.root_iff {i : Idx w} {f : Fold w} (u : f.Whole C) (h : i ∈ hs w) :
    f.pos (root w i) ∈ C ↔ f.pos i ∈ C := by
  by_cases s : i ∈ starts w
  · rw [root_start s]
  obtain ⟨a,b⟩ := not_not.mp (mt (start_iff h).mpr s)
  have e : (backTwo i).val+2 = i.val := by simp only [backTwo]; omega
  rw [root_step b e]
  exact (u.root_iff b).trans (u _ b _ h e)
termination_by i.val
decreasing_by omega

theorem Fold.common_port {f : Fold w} (cap : Isolated w) (hi : i ∈ hs w) (hj : j ∈ hs w)
    {z : Site} (a : z ∈ f.ports (f.pos i)) (b : z ∈ f.ports (f.pos j)) :
    root w i = root w j := by
  have ht := cap.prev_eq hi
  have ht' := cap.next_eq hi
  have ht₂ := cap.prev_eq hj
  have ht₂' := cap.next_eq hj
  simp only [f.ports_eq hi,f.ports_eq hj,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> simp only [f.avoid.eq_iff,Fin.ext_iff] at b
  · rcases b with e|e
    · exact congrArg _ (Fin.ext (by omega))
    exact root_step hj (by omega)
  rcases b with e|e
  · exact (root_step hi (by omega)).symm
  exact congrArg _ (Fin.ext (by omega))

end TriAPX
