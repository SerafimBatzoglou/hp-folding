module

public import FccHP.PhysicalMaximum

/-! Polynomial-time access to the exact selection returned from the single physical word, with no regularity or approximation promise on the point function. -/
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

theorem Board.sizes (a : Board src G code x) (h : 0 < bits) :
    Read src p (fun s t => ((G s).phase (proposals (G s) (code s) h (x s)) t).size) := by
  refine row _ ?_
  intro X r z q j w
  exact ((a.pull z q).one (t := j) h w).size

theorem Board.best (a : Board src G code x) (h : 0 < bits)
    (i : Value src (fun s => (u s).val)) (d : ∀ s, Cell (g s) (g s))
    (l : Value src (fun s => (d s).1.val)) (v : Value src (fun s => (d s).2.val)) :
    Holds src (fun s => (G s).decode (code s) h (x s) (u s) = some (d s)) := by
  let F := fun s j => (G s).phase (proposals (G s) (code s) h (x s)) j
  let H := fun s j => (List.finRange (p s)).argmax (fun t => (F s t).size) = some j ∧
    F s j (u s) = some (d s)
  have w : Rows src H := by
    constructor
    intro X r z q j b
    have b₁ := a.pull z q
    have b₂ := argMax b₁.roster.packets (b₁.sizes h) j b
    have b₃ := b₁.phaseCost (t := j) (u := fun y => u (z y))
      (l := fun y => (d (z y)).1) (v := fun y => (d (z y)).2) h
      b (reindex i z q) (reindex l z q) (reindex v z q)
    exact b₂.and b₃
  exact (w.exists_ a.roster.packets).iff fun s =>
    (best_iff (G s) (proposals (G s) (code s) h (x s)) (u s) (d s)).symm

theorem decode (h : 0 < bits) (a : TorusCost.Plan src G) (v : Value src p)
    (d : WordPrint.Codes src code) (z : Path src x) :
    Packing src (fun s => (G s).decode (code s) h (x s)) := by
  have b : Board src G code x := ⟨a,roster a v d,z⟩
  exact ⟨a.count,fun g q i => (b.pull g q).best (u := i) h⟩
end FccHP.Physical
