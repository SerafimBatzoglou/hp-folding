module

public import FccHP.PhysicalBoard

/-! Test one specified output pair at one phase, rejecting every conflict, regardless of the quality of the fold. -/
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

def proposals (G : Tripartite (Fin N) M) (c : Fin N → Fin K → Bits bits)
    (h : 0 < bits) (x : ℕ → Site) := (G.family c).candidate h x

theorem Board.phaseCost (a : Board src G code x) (h : 0 < bits)
    (b : Value src (fun s => (t s).val)) (i : Value src (fun s => (u s).val))
    (j : Value src (fun s => (l s).val)) (k : Value src (fun s => (v s).val)) :
    Holds src (fun s => (G s).phase (proposals (G s) (code s) h (x s)) (t s)
      (u s) = some (l s,v s)) := by
  let e := fun s => proposals (G s) (code s) h (x s)
  let F := fun s (w : Fin (g s)) (d : Cell (g s) (g s)) =>
    offer (G s) (e s) (t s) w d.1 d.2 → (l s = d.1 ∨ v s = d.2) → u s = w
  have m : Holds src (fun s => ∀ w d, F s w d) := by
    refine every (H := fun s w => ∀ d, F s w d) a.graph.count ?_
    intro X r z q w f
    have A := a.pull z q
    refine allCells (H := fun y => F (z y) (w y)) A.graph.count A.graph.count ?_
    intro Y m y d r' e₁ e₂
    have B := A.pull y d
    have h₁ := B.ok (t := fun s => t (z (y s))) (u := fun s => w (y s))
      (l := fun s => (r' s).1) (v := fun s => (r' s).2) h
      (reindex (reindex b z q) y d) (reindex f y d) e₁ e₂
    have h₂ := (equal (u := fun s => l (z (y s))) (v := fun s => (r' s).1)
      (reindex (reindex j z q) y d) e₁).or
      (equal (u := fun s => v (z (y s))) (v := fun s => (r' s).2)
        (reindex (reindex k z q) y d) e₂)
    exact h₁.implies (h₂.implies (equal (u := fun s => u (z (y s))) (v := fun s => w (y s))
      (reindex (reindex i z q) y d) (reindex f y d)))
  refine ((a.ok h b i j k).and m).iff ?_
  intro s
  rw [phase]
  simp only [Prod.forall,F,e,proposals]
end FccHP.Physical
