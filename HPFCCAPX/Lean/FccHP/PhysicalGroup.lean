module

public import FccHP.PhysicalAdvance

/-! The costs of a packet, a strand and the whole two-dimensional address follow from the same indexed roles. -/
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

variable {A : ∀ s, EdgeGroup bits (g s) (p s)}

structure Group (src : S → Data) (A : ∀ s, EdgeGroup bits (g s) (p s)) : Prop where
  edges : Value src g
  packets : Value src p
  get : ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun x => src (z x)) →
    ∀ i : ∀ x, Fin (g (z x)), Value r (fun x => (i x).val) →
    ∀ j : ∀ x, Fin (p (z x)), Value r (fun x => (j x).val) →
    Fixed r (fun x => A (z x) (i x) (j x))

theorem Group.pull (a : Group src A) {r : X → Data} (z : X → S) (q : Output r (fun x => src (z x))) :
    Group r (fun x => A (z x)) :=
  ⟨reindex a.edges z q,reindex a.packets z q,
    fun y u => a.get (fun x => z (y x)) (GateTape.post q y u)⟩

theorem Group.packetSizes (a : Group src A) (u : 0 < bits)
    (i : ∀ s, Fin (g s)) (w : Value src (fun s => (i s).val)) :
    Read src p (fun s j => (seven bits u).sizeOfStrand (packet u (A s (i s) j))) := by
  refine row _ ?_
  intro X r z h j v
  exact (a.get z h (fun x => i (z x)) (reindex w z h) j v).value
    (fun t _ => (seven bits u).sizeOfStrand (packet u t)) (fun _ => constant _ _)

theorem Group.widths (a : Group src A) (u : 0 < bits) :
    Read src g (fun s i => (seven bits u).sizeOfStrand ((A s).strands u i)) := by
  refine row _ ?_
  intro X r z h i w
  have t := reindex a.packets z h
  let F := fun x (j : Fin (p (z x))) => packet u (A (z x) (i x) j)
  have v := WordPrint.each t (fun x j => Format.letters ((seven bits u).strand (F x j)))
    (fun y b j l => (a.get _ (GateTape.post h y b) (fun x => i (y x))
      (reindex w y b) j l).run (fun d _ => Format.letters (printed u d))
      (fun _ => WordPrint.literal _ _))
  refine v.length.congr ?_
  intro x
  rw [WordPrint.serial,Format.letters_length,Alphabet.sizeOfStrand_eq]
  rfl
end FccHP.Physical
