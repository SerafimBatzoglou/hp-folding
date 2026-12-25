module
public import TriAPX.LexTile

/-! Bounded universal tests, including zero-length intervals. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code
namespace Check
variable {U R : Type} {k : U → R} {x : U → Tape} {p q : U → Prop}

theorem opposite (h : Check k x p) : Check k x (fun u => ¬p u) := by
  obtain ⟨y,t,e⟩ := h
  refine ⟨fun u => !(y u), (t.guard (.const _ _ [false]) (.const _ _ [true])).congr ?_,?_⟩
  · intro u
    dsimp only
    cases y u <;> rfl
  intro u
  dsimp only
  rw [←e]
  simp

theorem imp (h : Check k x p) (g : Check k x q) : Check k x (fun u => p u → q u) :=
  (h.opposite.or g).iff fun _ => or_iff_not_imp_left.trans (by simp)

theorem all {A : U → Type} (v : ∀ u, Numbering (A u)) (r : ∀ u, A u → Prop)
    (n : Count k x (fun u => (v u).n))
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, A (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => ((v (f w)).idx (j w)).val) →
      Check (fun w => k (f w)) z (fun w => r (f w) (j w))) :
    Check k x (fun u => ∀ j, r u j) := by
  apply (Check.some v (fun u i => ¬r u i) n
    (fun W f z j src idx => (h W f z j src idx).opposite)).opposite.iff
  intro u
  simp

theorem interval {n : U → ℕ} (a : Count k x n) (r : U → ℕ → Prop)
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Check (fun w => k (f w)) z (fun w => r (f w) (j w).val)) :
    Check k x (fun u => ∀ j ∈ range (n u), r u j) := by
  apply (Check.all (fun u => Numbering.fin (n u)) (fun u i => r u i.val) a h).iff
  intro u
  simp [Fin.forall_iff]

end Check
end TriAPX.Program
