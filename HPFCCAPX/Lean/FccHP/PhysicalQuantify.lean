module

public import FccHP.PhysicalPrune

/-! Reusable bounded quantification on graph indices, including size zero. -/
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

theorem every {H : ∀ s, Fin (n s) → Prop} (a : Value src n)
    (f : ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun x => src (z x)) →
      ∀ j : ∀ x, Fin (n (z x)), Value r (fun x => (j x).val) → Holds r (fun x => H (z x) (j x))) :
    Holds src (fun s => ∀ i, H s i) :=
  Rows.all ⟨f⟩ a

theorem existsFin {H : ∀ s, Fin (n s) → Prop} (a : Value src n)
    (f : ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun x => src (z x)) →
      ∀ j : ∀ x, Fin (n (z x)), Value r (fun x => (j x).val) → Holds r (fun x => H (z x) (j x))) :
    Holds src (fun s => ∃ i, H s i) :=
  Rows.exists_ ⟨f⟩ a

theorem someCell {H : ∀ s, Cell (g s) (p s) → Prop}
    (a : Value src g) (b : Value src p)
    (f : ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun x => src (z x)) →
      ∀ j : ∀ x, Cell (g (z x)) (p (z x)), Value r (fun x => (j x).1.val) →
      Value r (fun x => (j x).2.val) → Holds r (fun x => H (z x) (j x))) :
    Holds src (fun s => ∃ i, H s i) :=
  (allCells (H := fun s i => ¬ H s i) a b (fun z u j q v => (f z u j q v).not)).not.iff
    fun _ => by simp

theorem equal {u v : ∀ s, Fin (n s)} (p : Value src (fun s => (u s).val))
    (q : Value src (fun s => (v s).val)) : Holds src (fun s => u s = v s) :=
  (holds (p.eq q)).iff fun _ => Fin.ext_iff.symm

theorem le (p : Value src i) (q : Value src j) : Holds src (fun s => i s ≤ j s) :=
  (holds (q.lt p)).not.iff fun _ => not_lt
end FccHP.Physical
