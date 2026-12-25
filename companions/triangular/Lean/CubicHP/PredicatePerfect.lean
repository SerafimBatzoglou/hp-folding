module

public import CubicHP.PredicateRows

/-! The auxiliary bit at depth i indicates prefix agreement.
    Satisfying inputs extend to all blocks, including arity zero. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

variable {l m k : ℕ} (T : Tests l m k) (x : Assignment m)

def agrees (b : Block l k) (i : Fin (k+1)) :=
  ∀ j : Fin k, j.val < i.val → read T x b.1 j = b.2 j

instance (b : Block l k) (i : Fin (k+1)) : Decidable (agrees T x b i) := by
  unfold agrees
  infer_instance

def extend (u : Fin (vars l m k)) : Bit :=
  match wire.symm u with
  | .inl i => x i
  | .inr (b,i) => if agrees T x b i then 1 else 0

theorem extension : project (extend T x) = x := by
  funext i
  simp [project,extend]

theorem state_eq (b : Block l k) (i : Fin (k+1)) :
    state (extend T x) b i = if agrees T x b i then 1 else 0 := by
  simp [state,extend]

theorem complete (h : ∀ i, T.accepts i (read T x i) = true) :
    ∀ c, TrueAt (formula T) (extend T x) c := by
  intro c
  obtain ⟨⟨b,r⟩,rfl⟩ := number.surjective c
  rw [true_iff]
  rcases r with a|i
  · rw [unit_iff]
    split
    · rw [state_eq,ite_eq_left]
      intro j hj
      exact (Nat.not_lt_zero _ hj).elim
    · rename_i no
      rw [state_eq,ite_eq_right]
      intro full
      have same : read T x b.1 = b.2 := funext (fun j => full j j.isLt)
      exact no (.inr (same ▸ h b.1))
  · rw [transition,extension,state_eq,state_eq]
    by_cases pre : agrees T x b i.castSucc
    · by_cases hit : x (T.address b.1 i) = neg (b.2 i)
      · exact .inr (.inl hit)
      · refine .inr (.inr (ite_eq_left ?_))
        intro j hj
        by_cases lt : j.val < i.val
        · exact pre j lt
        · have eq : j = i := Fin.ext (by simp only [Fin.val_succ] at hj; omega)
          subst j
          exact alternative _ _ hit
    · exact .inl (ite_eq_right pre)

end CubicHP.Constraint
