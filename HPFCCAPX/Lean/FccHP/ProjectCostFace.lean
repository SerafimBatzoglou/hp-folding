module

public import FccHP.ProjectCostArcs

/-! A chosen face is an unordered set of three directed arcs. Test equality in both directions without assuming that the supplied selection is valid. -/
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

theorem inFace (a : TripleCost.Plan src Z) (k : Value src (fun s => (k₀ s).val))
    (l : Value src (fun s => (l₀ s).val)) (r : Value src (fun s => (r₀ s).val))
    (b : Known src a₀) :
    Holds src (fun s => a₀ s ∈ Torus.face (Z s) (k₀ s) (l₀ s) (r₀ s)) := by
  have x := b.eq (knownRow a 0 l)
  have y := b.eq (knownRow a 1 r)
  have z := b.eq (knownRow a 2 k)
  exact (x.or (y.or z)).iff fun _ => by simp [Torus.face]

theorem inLower (a : TripleCost.Plan src Z) (i : Value src (fun s => (i₀ s).val))
    (b : Known src a₀) (x : Point) :
    Holds src (fun s => a₀ s ∈ lower (Z s) (i₀ s) x) :=
  (finite (H := fun s d => a₀ s = arc (Z s) (i₀ s) x d)
    (fun d => b.eq (knownArc a i x d))).iff fun _ => mem_lower.symm

theorem sameFace (a : TripleCost.Plan src Z) (i : Value src (fun s => (i₀ s).val))
    (k : Value src (fun s => (k₀ s).val)) (l : Value src (fun s => (l₀ s).val))
    (r : Value src (fun s => (r₀ s).val)) (x : Point) :
    Holds src (fun s => lower (Z s) (i₀ s) x = Torus.face (Z s) (k₀ s) (l₀ s) (r₀ s)) := by
  have y := allFixed (H := fun s d => arc (Z s) (i₀ s) x d ∈ Torus.face (Z s) (k₀ s) (l₀ s) (r₀ s))
    (fun d => inFace a k l r (knownArc a i x d))
  have z := (inLower a i (knownRow a 0 l) x).and
    ((inLower a i (knownRow a 1 r) x).and (inLower a i (knownRow a 2 k) x))
  refine (y.and z).iff ?_
  intro s
  constructor
  · rintro ⟨p,q⟩
    apply Finset.Subset.antisymm
    · intro b e
      obtain ⟨d,rfl⟩ := mem_lower.mp e
      exact p d
    intro b e
    simp only [Torus.face,Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · exact q.1
    · exact q.2.1
    exact q.2.2
  intro e
  constructor
  · intro d
    rw [← e]
    exact mem_lower.mpr ⟨d,rfl⟩
  rw [e]
  simp [Torus.face]
end FccHP.ProjectCost
