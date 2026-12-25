module

public import FccHP.ClauseHoles

/-! A false choice propagates around each intact variable cycle by a
collision in the second part. No separate charge for that part is needed. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

variable {L : Finset (Fin (21*l))} {k : Fin l}

def clean (F : Formula v l) (L : Finset (Fin (21*l))) (z : Fin v) :=
  ∀ x, F.name x = z → Sum.inl x ∉ holes F L

def decode (F : Formula v l) (L : Finset (Fin (21*l))) (z : Fin v) :=
  if ∃ x, F.name x = z ∧ choice x false ∈ L then false else true

theorem propagate (h : Torus.Matching (scheme F) L) (ok : clean F L (F.name x))
    (a : choice x false ∈ L) : choice (after F x) false ∈ L := by
  obtain ⟨b,t⟩ := has_choice (ok _ (after_name F x))
  cases b
  · exact t
  have e := h 1 a t (by simp [dest])
  simp at e

theorem consistent (h : Torus.Matching (scheme F) L) (ok : clean F L (F.name x)) :
    choice x (decode F L (F.name x)) ∈ L := by
  unfold decode
  split
  · rename_i e
    obtain ⟨y,t,u⟩ := e
    apply cycle (P := fun z => choice z false ∈ L) t.symm u
    intro z w b
    exact propagate h (by rw [w,t]; exact ok) b
  rename_i e
  obtain ⟨b,u⟩ := has_choice (ok x rfl)
  cases b
  · exact False.elim (e ⟨x,rfl,u⟩)
  exact u

theorem correct (h : Torus.Matching (scheme F) L) (ok : clean F L (F.name x))
    (a : special x ∈ L) : decode F L (F.name x) = F.sign x := by
  by_contra e
  have t : (!decode F L (F.name x)) = F.sign x := by
    cases g : decode F L (F.name x) <;> cases u : F.sign x <;> simp_all
  exact choice_ne_special x x _ (h 2 (consistent h ok) a (by simp [t]))

end FccHP.Clause
