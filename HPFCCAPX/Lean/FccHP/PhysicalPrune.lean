module

public import FccHP.PhysicalCandidate

/-! Characterize simultaneous pruning on both sides by excluding every other conflicting verified proposal. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

theorem keep {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (c : I → Option (J × J)) (i : I) (l r : J) :
    Thin.prune c i = some (l,r) ↔ c i = some (l,r) ∧
      ∀ j a b, c j = some (a,b) → (l = a ∨ r = b) → i = j := by
  constructor
  · intro h
    obtain ⟨e,f,g⟩ := Thin.kept h
    refine ⟨e,?_⟩
    intro j a b v w
    rcases w with q|q
    · exact Thin.unique_iff.mp f j (by simp [Thin.left,e,v,q])
    exact Thin.unique_iff.mp g j (by simp [Thin.right,e,v,q])
  rintro ⟨e,k⟩
  have p : Thin.unique (Thin.left c) i := by
    refine Thin.unique_iff.mpr ?_
    intro j q
    cases z : c j with
    | none => simp [Thin.left,e,z] at q
    | some v => exact k j v.1 v.2 z (.inl (by simpa [Thin.left,e,z] using q))
  have q : Thin.unique (Thin.right c) i := by
    refine Thin.unique_iff.mpr ?_
    intro j g
    cases z : c j with
    | none => simp [Thin.right,e,z] at g
    | some v => exact k j v.1 v.2 z (.inr (by simpa [Thin.right,e,z] using g))
  unfold Thin.prune
  rw [p,q]
  exact e

open Tripartite

def offer (G : Tripartite (Fin N) M) (c : Inner M K → Option (Side M K × Side M K))
    (t : Fin K) (i a b : Fin M) :=
  G.verified c (i,t) = some ((a,t),(b,t))

theorem phase (G : Tripartite (Fin N) M) (c : Inner M K → Option (Side M K × Side M K))
    (t : Fin K) (i l r : Fin M) :
    G.phase c t i = some (l,r) ↔ offer G c t i l r ∧
      ∀ j a b, offer G c t j a b → (l = a ∨ r = b) → i = j := by
  rw [phase_iff,keep]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h j a b v q
    exact congrArg Prod.fst (h (j,t) (a,t) (b,t) v (by simpa using q))
  intro h j a b v q
  obtain ⟨_,e,f,_⟩ := verified_iff.mp v
  rcases j with ⟨j,z⟩
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,w⟩
  change u = z at e
  change w = z at f
  subst u w
  have eq : t = z := by simp at q; tauto
  subst z
  exact Prod.ext (h j a b v (by simpa using q)) rfl
end FccHP.Physical
