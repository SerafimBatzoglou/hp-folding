module
public import TriAPX.SourceRatio

/-! The converter always retains a feasible solution. Failed decodes
and infeasible strings cannot displace the baseline. -/
@[expose] public section
namespace TriAPX.Source

structure Task (α : Type) where
  sense : Sense
  valid : α → Bool
  value : α → ℕ
  seed : α
  feasible : valid seed = true

namespace Task
variable {α : Type} (Q : Task α) (r : Ratio)

def hits (i : ℕ) (x : α) :=
  Q.valid x = true ∧ r.meets Q.sense (Q.value Q.seed) (Q.value x) i

def coarse (R : ℕ) := ∀ z, Q.valid z = true →
  Ratio.baseline Q.sense R (Q.value Q.seed) (Q.value z)

def achieves (y : α) :=
  Q.valid y = true ∧ ∀ z, Q.valid z = true → r.within Q.sense (Q.value y) (Q.value z)

def compare (x y : α) :=
  match Q.sense with
  | .maximize => if Q.value x ≤ Q.value y then y else x
  | .minimize => if Q.value y ≤ Q.value x then y else x

def select : List (Option α) → α
  | [] => Q.seed
  | none :: l => select l
  | some x :: l => if Q.valid x then Q.compare x (select l) else select l

theorem compareSpec {x y : α} (a : Q.valid x = true) (b : Q.valid y = true) (i : ℕ) :
    (Q.hits r i x ∨ Q.hits r i y) → Q.hits r i (Q.compare x y) := by
  cases e : Q.sense <;> simp only [hits,Ratio.meets,e,compare,a,b,true_and]
  · split
    · rename_i l
      exact fun h => ⟨b,h.elim (fun u => u.trans (Nat.mul_le_mul_right _ l)) id⟩
    rename_i l
    exact fun h => ⟨a,h.elim id (fun u => u.trans (Nat.mul_le_mul_right _ (le_of_not_ge l)))⟩
  split
  · rename_i l
    exact fun h => ⟨b,h.elim (fun u => (Nat.mul_le_mul_right _ l).trans u) id⟩
  rename_i l
  exact fun h => ⟨a,h.elim id (fun u => (Nat.mul_le_mul_right _ (le_of_not_ge l)).trans u)⟩

theorem initial (l : List (Option α)) : Q.hits r 0 (Q.select l) := by
  induction l with
  | nil => exact ⟨Q.feasible,r.start _ _⟩
  | cons x l ih =>
    cases x with
    | none => exact ih
    | some x =>
      rw [select]
      split
      · rename_i a
        exact Q.compareSpec r a ih.1 _ (Or.inr ih)
      exact ih

theorem selected {l : List (Option α)} {x : α} {i : ℕ}
    (m : some x ∈ l) (h : Q.hits r i x) : Q.hits r i (Q.select l) := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    cases y with
    | none => exact ih (by simpa using m)
    | some y =>
      rw [select]
      rcases List.mem_cons.mp m with e|e
      · obtain rfl := Option.some.inj e
        rw [ite_eq_left h.1]
        exact Q.compareSpec r h.1 (Q.initial r l).1 _ (Or.inl h)
      split
      · rename_i a
        exact Q.compareSpec r a (ih e).1 _ (Or.inr (ih e))
      exact ih e

theorem guarantee {R : ℕ} (alg : Q.coarse R) (l : List (Option α))
    (h : ∀ j : Fin (r.steps R), (∃ x, Q.hits r j.val x) →
      ∃ y, some y ∈ l ∧ Q.hits r j.val y) : Q.achieves r (Q.select l) := by
  refine ⟨(Q.initial r l).1,fun z vz => r.sufficient (alg z vz) (Q.initial r l).2 ?_⟩
  intro j u
  obtain ⟨y,m,a⟩ := h j ⟨z,vz,u⟩
  exact (Q.selected r m a).2

end Task
end TriAPX.Source
