module

public import FccHP.PhysicalRoster

/-! Split the side index at the graph edge count, preserving the exact order of the AB and BC groups. -/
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

variable {D₀ : ∀ s, Family bits (p s) (g s)}

theorem DataRows.pull {e : ∀ s, EdgeData bits (p s) (g s)} (a : DataRows src e)
    {r : X → Data} (z : X → S) (q : Output r (fun x => src (z x))) :
    DataRows r (fun x => e (z x)) :=
  ⟨fun y u => a.get (fun x => z (y x)) (GateTape.post q y u)⟩

theorem Roster.pull (a : Roster src D₀) {r : X → Data} (z : X → S)
    (q : Output r (fun x => src (z x))) :
    Roster r (fun x => D₀ (z x)) :=
  ⟨reindex a.edges z q,reindex a.packets z q,a.ab.pull z q,a.bc.pull z q,a.ac.pull z q⟩

theorem Roster.middle (a : Roster src D₀) :
    Group src (fun s => (D₀ s).middle) :=
  ⟨a.edges,a.packets,fun z b i q j v => (a.ac.get z b i q j v).map
    (fun w k => acRole (w.1 k) (w.2 k))⟩

theorem Roster.sides (a : Roster src D₀) :
    Group src (fun s => (D₀ s).sides) := by
  refine ⟨(constant _ 2).mul a.edges,a.packets,?_⟩
  intro X r z b i q j v
  have e := reindex a.edges z b
  let H := fun x => (i x).val < g (z x)
  refine switch (H := H) (q.lt e) ?_ ?_
  · let f := fun x : Subtype H => x.val
    have u := input (fun x => r (f x))
    have k := a.ab.get (fun x => z (f x)) (GateTape.post b f u)
      (fun x => ⟨(i (f x)).val,x.property⟩) (reindex q f u)
      (fun x => j (f x)) (reindex v f u)
    refine (k.map (fun w => WordPrint.group true w.1 w.2)).congr _ ?_
    intro x
    simp only [Family.sides,Family.outer,dite_eq_left (show (i x.val).val < g (z x.val) from x.property)]
    rfl
  · let f := fun x : {x // ¬ H x} => x.val
    have u := input (fun x => r (f x))
    have k := a.bc.get (fun x => z (f x)) (GateTape.post b f u)
      (fun x => ⟨(i (f x)).val-g (z (f x)),by
        have l := (i (f x)).isLt
        omega⟩) (reindex (q.sub e) f u) (fun x => j (f x)) (reindex v f u)
    refine (k.map (fun w => WordPrint.group false w.1 w.2)).congr _ ?_
    intro x
    simp only [Family.sides,Family.outer,dite_eq_right (show ¬ (i x.val).val < g (z x.val) from x.property)]
    rfl
end FccHP.Physical
