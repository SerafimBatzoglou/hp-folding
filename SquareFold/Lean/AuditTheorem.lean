import SquareFold.FinalTheorem
import Lean.Util.CollectAxioms

/-! Audit against a literal list of four moves. The optimization witnesses
and the library's HP decoder do not occur in the audit statement. -/
namespace IndependentAudit
open SquareFold NPComplete.CookLevin
variable {n : ℕ}

def neighbor (x y : ℤ × ℤ) : Prop :=
  y - x ∈ ({(1,0),(-1,0),(0,1),(0,-1)} : Finset (ℤ × ℤ))

instance (x y : ℤ × ℤ) : Decidable (neighbor x y) := by unfold neighbor; infer_instance

def path (p : Fin n → ℤ × ℤ) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin n, i.val + 1 = j.val → neighbor (p i) (p j)

def contacts (s : List Bool) (p : Fin s.length → ℤ × ℤ) : ℕ :=
  (Finset.univ.filter fun ij : Fin s.length × Fin s.length =>
    (s.get ij.1 = true ∧ s.get ij.2 = true) ∧
    ij.1.val + 1 < ij.2.val ∧ neighbor (p ij.1) (p ij.2)).card

theorem direction (x y : ℤ × ℤ) : neighbor x y ↔ Public.adjacent x y := by
  simp only [neighbor,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub,Public.adjacent]
  omega

theorem valid (p : Fin n → ℤ × ℤ) : path p ↔ Public.walk p := by
  simp only [path,Public.walk,direction]

theorem count (s : List Bool) (p : Fin s.length → ℤ × ℤ) :
    contacts s p = Public.score s.get p := by
  simp only [contacts,Public.score,direction]

/-- A single supported machine with an ordinary polynomial clock. The
score comparison has no restriction on the competing path's start or end. -/
theorem direct :
    ∃ tm : TM0ComputableAux Bool, ∃ clock : Polynomial ℕ, ∀ s : List Bool,
      MachineOutputsInTime tm.M (s.map some) ((algorithm s).map some)
        (clock.eval s.length) ∧
      (algorithm s).length = 3 * (s.length - 1) ∧
      (Public.parse (algorithm s)).isSome ∧
      path (Public.position (n := s.length) (algorithm s)) ∧
      ∀ p, path p → (69 * contacts s p + 199) / 200 ≤
        contacts s (Public.position (algorithm s)) := by
  obtain ⟨tm⟩ := algorithm_poly
  refine ⟨tm.toTM0ComputableAux,tm.time,fun s => ?_⟩
  have good := algorithm_correct s
  obtain ⟨parse,legal,bound⟩ := Public.actual good
  obtain ⟨_,_,_,_,len,_⟩ := good
  refine ⟨tm.outputsFun s,len,parse,(valid _).mpr legal,fun p h => ?_⟩
  rw [count,count]
  exact bound p ((valid _).mp h)

#print algorithm
#print Public.parse
#print Public.position
#print Public.result
#print Public.Theorem
#print TM0ComputableAux
#print Turing.TM0.Supports
#print MachineOutputsInTime
#check beyond_one_third
#check direct
#print axioms direct
#print axioms beyond_one_third

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``certified, ``binary_guarantee, ``algorithm_poly,
              ``algorithm_correct, ``decoded_approximation, ``beyond_one_third, ``direct] do
    for ax in ← collectAxioms thm do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {thm}"

end IndependentAudit
