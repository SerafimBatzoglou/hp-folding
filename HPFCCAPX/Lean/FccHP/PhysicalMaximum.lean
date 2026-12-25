module

public import FccHP.PhysicalSelection

/-! The decoder breaks ties by the first phase. Compare counts with every row and compare indices whenever counts tie. -/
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

theorem maximum (f : Fin N → ℕ) (i : Fin N) :
    (List.finRange N).argmax f = some i ↔
      ∀ j, f j ≤ f i ∧ (f i ≤ f j → i.val ≤ j.val) := by
  simp [List.argmax_eq_some_iff,forall_and]

theorem argMax {f : ∀ s, Fin (n s) → ℕ} (a : Value src n) (b : Read src n f)
    (i : ∀ s, Fin (n s)) (c : Value src (fun s => (i s).val)) :
    Holds src (fun s => (List.finRange (n s)).argmax (f s) = some (i s)) := by
  let H := fun s j => f s j ≤ f s (i s) ∧ (f s (i s) ≤ f s j → (i s).val ≤ j.val)
  have d := b.atRow id (input _) i c
  have p : Rows src H := by
    constructor
    intro X r z q j w
    have e := b.atRow z q j w
    have v := reindex d z q
    exact (le e v).and ((le v e).implies (le (reindex c z q) w))
  exact (p.all a).iff fun _ => (maximum _ _).symm

theorem best_iff (G : Tripartite (Fin N) M) (c : Inner M K → Option (Side M K × Side M K))
    (i : Fin M) (d : Cell M M) :
    G.best c i = some d ↔ ∃ j, (List.finRange K).argmax (fun t => (G.phase c t).size) =
      some j ∧ G.phase c j i = some d := by
  unfold Tripartite.best
  cases (List.finRange K).argmax (fun t => (G.phase c t).size) <;> simp
end FccHP.Physical
