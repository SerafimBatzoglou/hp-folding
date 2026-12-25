module

public import FccHP.TestChain

/-! Extend a passing assignment by the actual prefix comparisons. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

def agrees (p r : Pattern w) (d : Fin (w+1)) :=
  ∀ j : Fin w, j.val < d.val → p j = r j

instance agreesDec (p r : Pattern w) (d : Fin (w+1)) : Decidable (agrees p r d) := by
  unfold agrees
  infer_instance

def extend (T : System v m w) (a : Assignment v) : Assignment (vars v m w) := fun x =>
  match (label v m w).symm x with
  | .inl y => a y
  | .inr ((i,p),j) => decide (agrees (input T a i) p j)

@[simp] theorem restrict_extend (T : System v m w) (a : Assignment v) :
    restrict m w (extend T a) = a := by
  funext x
  simp [restrict,extend,old]

@[simp] theorem extend_flag (T : System v m w) (a : Assignment v) (i : Fin m) (p : Pattern w)
    (j : Fin (w+1)) : extend T a (flag v i p j) = decide (agrees (input T a i) p j) := by
  simp [extend,flag]

theorem respects_if (p : Pattern w) (s : Step w)
    (ok : s = .inl true → input T a i = p → Pass T a i) :
    Good (build T) (extend T a) (clause i p s) := by
  rcases s with (t | j)
  · cases t
    · rw [start,extend_flag,decide_eq_true_eq]
      intro j h
      exact absurd h (Nat.not_lt_zero _)
    rw [finish,extend_flag,decide_eq_false_iff_not]
    by_cases h : agrees (input T a i) p (Fin.last w)
    · have e : input T a i = p := funext (fun j => h j j.isLt)
      rw [← e]
      exact .inl (ok rfl e)
    exact .inr h
  rw [step,restrict_extend,extend_flag,extend_flag,decide_eq_true_eq,decide_eq_false_iff_not]
  by_cases e : agrees (input T a i) p j.castSucc
  · by_cases h : input T a i j = p j
    · right; right
      intro d ld
      have t : d.val < j.val+1 := ld
      rcases Nat.lt_succ_iff_lt_or_eq.mp t with u | u
      · exact e _ u
      rw [Fin.ext u]
      exact h
    exact .inr (.inl h)
  exact .inl e

theorem respects (ok : Pass T a i) (p : Pattern w) (s : Step w) :
    Good (build T) (extend T a) (clause i p s) :=
  respects_if p s (fun _ _ => ok)

theorem perfect (s : Satisfiable T) : Clause.Satisfiable (build T) := by
  obtain ⟨a,h⟩ := s
  refine ⟨extend T a,?_⟩
  intro k
  obtain ⟨⟨⟨i,p⟩,t⟩,rfl⟩ := (row m w).surjective k
  exact respects (h i) p t

end FccHP.Test
