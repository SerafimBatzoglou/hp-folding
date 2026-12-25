module

public import FccHP.PhysicalPhase

/-! Random access to a packing as its graph of pairs. Count exactly the nonempty AC slots. -/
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

open Tripartite
variable {G : ∀ s, Tripartite (Fin (n s)) (g s)}
  {code : ∀ s, Fin (n s) → Fin (p s) → Bits bits} {x : S → ℕ → Site}
  {t : ∀ s, Fin (p s)} {u l v : ∀ s, Fin (g s)}

structure Packing (src : S → Data) (w : ∀ s, Selection (g s)) : Prop where
  edges : Value src g
  get : ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun y => src (z y)) →
    ∀ i : ∀ y, Fin (g (z y)), Value r (fun y => (i y).val) →
    ∀ d : ∀ y, Cell (g (z y)) (g (z y)), Value r (fun y => (d y).1.val) →
      Value r (fun y => (d y).2.val) → Holds r (fun y => w (z y) (i y) = some (d y))

variable {w : ∀ s, Selection (g s)}

theorem Packing.pull (a : Packing src w) {r : X → Data} (z : X → S)
    (q : Output r (fun y => src (z y))) :
    Packing r (fun y => w (z y)) :=
  ⟨reindex a.edges z q,fun l u => a.get _ (GateTape.post q l u)⟩

theorem Packing.present (a : Packing src w) (i : Value src (fun s => (u s).val)) :
    Holds src (fun s => (w s (u s)).isSome = true) := by
  have q := someCell (H := fun s d => w s (u s) = some d) a.edges a.edges
    (fun z h => a.get z h (fun y => u (z y)) (reindex i z h))
  exact q.iff fun _ => Option.isSome_iff_exists.symm

theorem Packing.size (a : Packing src w) : Value src (fun s => (w s).size) := by
  have d : Rows src (fun s i => (w s i).isSome = true) :=
    ⟨fun z h i q => (a.pull z h).present (u := i) q⟩
  refine (d.count a.edges).congr ?_
  intro s
  simp only [Selection.size,Finset.card_filter,mark_eq,flag]

theorem Board.one (a : Board src G code x) (h : 0 < bits)
    (b : Value src (fun s => (t s).val)) :
    Packing src (fun s => (G s).phase (proposals (G s) (code s) h (x s)) (t s)) := by
  refine ⟨a.graph.count,?_⟩
  intro X r z q i f d w y
  exact (a.pull z q).phaseCost (t := fun s => t (z s)) (u := i)
    (l := fun s => (d s).1) (v := fun s => (d s).2) h (reindex b z q) f w y
end FccHP.Physical
