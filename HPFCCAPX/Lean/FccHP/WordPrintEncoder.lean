module

public import FccHP.WordPrintWord

/-! Isolate the remaining forward computation at one code symbol. The hypothesis here is an explicit outstanding obligation. -/
@[expose] public section
namespace FccHP.WordPrint
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Seven Alphabet
open Format (Input)
open Column (reindex Read)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {bits : ℕ} {p g d : S → ℕ} {pos : 0 < bits}

def Access (big : Large r) :=
  ∀ {X : Type} {w : X → Data} {m : X → ℕ}, Value w m →
    ∀ i : ∀ x, Fin (m x), Value w (fun x => (i x).val) →
    ∀ j : ∀ x, Fin (packets r (height big (m x))), Value w (fun x => (j x).val) →
      Digits w (fun x => Tape.encode big (m x) (i x) (j x))

theorem graph {G : ∀ s, Tripartite (Fin (n s)) (g s)}
    {big : Large r} (h : Access big) (a : TorusCost.Plan src G) :
    Output src (fun s => RepeatCost.encode big (G s)) := by
  have v := (HeightCost.shape big a.names).2.2
  refine word big.bits_pos a v (c := fun s => Tape.encode big (n s)) ?_
  intro X w z u i b j d
  exact h (reindex a.names z u) i b j d

variable {P : Source.Problem} (A : Source.Algorithm P)

theorem encoder (h : ∀ r, ∀ big : Large r, Access big) (v : 1 < R) :
    ∃ f, Fast f ∧ ∀ u, P.valid u → f u = A.instanceMap v u := by
  by_cases q : (A.b : ℚ) ≤ R
  · refine ⟨fun _ => Stream.hpph,⟨Stream.fixed.unary⟩,fun u a => (Stream.loose A v q a []).1.symm⟩
  obtain ⟨p,e⟩ := RepeatCost.planned A v (not_le.mp q)
  obtain ⟨f,g,w⟩ := graph (h _ (Graded.parameter_ok _ _ _).1) p
  exact ⟨f,g,fun s a => (w s).trans (e s a).symm⟩

end FccHP.WordPrint
