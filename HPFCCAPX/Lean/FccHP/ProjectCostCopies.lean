module

public import FccHP.CorrectCostReceive

/-! Access a single copy of the decoded packing by computed offsets. Cross-copy entries are rejected even without a packing promise. -/
@[expose] public section
namespace FccHP.ProjectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Physical (Rows Holds holds every existsFin allCells someCell le Cell)
open ProbeCost (row tally)
variable {S X : Type} {src : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Tripartite Graded

theorem restrict {I : Type} {f : I → ℕ} (e : (Σ i, Fin (f i)) ≃ Fin N)
    (w : Selection N) (i : I) (x y z : Fin (f i)) :
    restrictPack e w i x = some (y,z) ↔ w (idx e i x) = some (idx e i y,idx e i z) := by
  have v (j : Fin N) (a : Fin (f i)) : localID e i j = some a ↔ idx e i a = j := by
    constructor
    · intro h
      have t := List.find?_some h
      exact beq_iff_eq.mp t
    rintro rfl
    exact local_idx
  cases u : w (idx e i x) with
  | none => simp [restrictPack,u]
  | some d =>
    obtain ⟨a,b⟩ := d
    simp [restrictPack,u,Option.bind_eq_some_iff,v]
    tauto

variable {r : ℕ} {f : S → Fin K → ℕ} (a : RepeatCost.Array src f)
variable (i₀ : Fin K) {j₀ : ∀ s, Fin (copies r (f s) i₀)}

include a in
theorem edge (v : Value src (fun s => (j₀ s).val)) (l : ∀ s, Fin (f s i₀))
    (p : Value src (fun s => (l s).val)) :
    Value src (fun s => (idx (edgeNumber r (f s)) ⟨i₀,j₀ s⟩ (l s)).val) :=
  ((RepeatCost.offsetCost r a a i₀).add ((v.mul (a i₀)).add p)).congr
    fun _ => (RepeatCost.edge _ _ _ _ _).symm

include a in
theorem localCost (v : Value src (fun s => (j₀ s).val))
    {w : ∀ s, Selection (total r (f s))} (p : Physical.Packing src w) :
    Physical.Packing src (fun s => localPack r (f s) (w s) i₀ (j₀ s)) := by
  refine ⟨a i₀,?_⟩
  intro X t z h k b u c d
  have y := edge (r := r) (f := fun x => f (z x)) (j₀ := fun x => j₀ (z x))
    (fun i => reindex (a i) z h) i₀ (reindex v z h)
  let id₀ := fun x => idx (edgeNumber r (f (z x))) (⟨i₀,j₀ (z x)⟩ : BlockID r (f (z x)))
  exact (p.get z h (fun x => id₀ x (k x)) (y k b)
    (fun x => (id₀ x (u x).1,id₀ x (u x).2))
    (y (fun x => (u x).1) c) (y (fun x => (u x).2) d)).iff fun _ =>
      (restrict _ _ _ _ _ _).symm
end FccHP.ProjectCost
