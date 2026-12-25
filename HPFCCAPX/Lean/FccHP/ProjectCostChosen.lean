module

public import FccHP.ProjectCostFace

/-! Search all selected triples for a particular face property. Use the supplied selection as a predicate, including its empty rows. -/
@[expose] public section
namespace FccHP.ProjectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Physical (Rows Holds holds every existsFin allCells someCell le Cell)
open ProbeCost (row tally)
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Torus
variable {Z : ∀ s, Scheme (n s) (m s)} {w : ∀ s, Selection (count (n s) (m s))}
  {k₀ l₀ r₀ : ∀ s, Torus.Index (n s) (m s)} {i₀ : ∀ s, Fin (m s)}
  {a₀ b₀ : ∀ s, Arc (n s) (m s)}

theorem search (p : Physical.Packing src w) (H : ∀ s, Face (n s) (m s) → Prop)
    (k : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ i : ∀ x, Torus.Index (n (g x)) (m (g x)), Value r (fun x => (i x).val) →
      ∀ d : ∀ x, Cell (count (n (g x)) (m (g x))) (count (n (g x)) (m (g x))),
        Value r (fun x => (d x).1.val) → Value r (fun x => (d x).2.val) →
        Holds r (fun x => H (g x) (Torus.face (Z (g x)) (i x) (d x).1 (d x).2))) :
    Holds src (fun s => ∃ l ∈ chosen (Z s) (w s), H s l) := by
  let F := fun s i (d : Torus.Index (n s) (m s) × Torus.Index (n s) (m s)) =>
    w s i = some d ∧ H s (Torus.face (Z s) i d.1 d.2)
  have v : Rows src (fun s i => ∃ d, F s i d) := by
    constructor
    intro X r g q i b
    have e := reindex p.edges g q
    refine someCell (H := fun x => F (g x) (i x)) e e ?_
    intro Y m z l d u t
    have f := GateTape.post q z l
    have j := reindex b z l
    exact (p.get _ f (fun x => i (z x)) j d u t).and
      (k _ f (fun x => i (z x)) j d u t)
  refine (v.exists_ p.edges).iff ?_
  intro s
  constructor
  · rintro ⟨i,⟨l,r⟩,a,h⟩
    exact ⟨_,chosen_iff.mpr ⟨i,l,r,a,rfl⟩,h⟩
  rintro ⟨L,d,h⟩
  obtain ⟨i,l,r,a,rfl⟩ := chosen_iff.mp d
  exact ⟨i,(l,r),a,h⟩

theorem hasLower (a : TripleCost.Plan src Z) (p : Physical.Packing src w)
    (i : Value src (fun s => (i₀ s).val)) (x : Point) :
    Holds src (fun s => lower (Z s) (i₀ s) x ∈ chosen (Z s) (w s)) := by
  have y := search (Z := Z) p (fun s f => lower (Z s) (i₀ s) x = f)
    (fun g q k b d v l => sameFace (i₀ := fun j => i₀ (g j)) (k₀ := k)
      (l₀ := fun j => (d j).1) (r₀ := fun j => (d j).2)
      (TorusCost.pull a g q) (reindex i g q) b v l x)
  exact y.iff fun _ => by simp
end FccHP.ProjectCost
