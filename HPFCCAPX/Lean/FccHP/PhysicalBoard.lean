module

public import FccHP.PhysicalQuantify

/-! Access every proposal and verify all three endpoint names using the actual repeated graph and code. -/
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

structure Board (src : S → Data) (G : ∀ s, Tripartite (Fin (n s)) (g s))
    (c : ∀ s, Fin (n s) → Fin (p s) → Bits bits) (x : S → ℕ → Site) : Prop where
  graph : TorusCost.Plan src G
  roster : Roster src (fun s => (G s).family (c s))
  path : Path src x

theorem Board.pull (a : Board src G code x) {r : X → Data} (z : X → S)
    (q : Output r (fun y => src (z y))) :
    Board r (fun y => G (z y)) (fun y => code (z y)) (fun y => x (z y)) :=
  ⟨RepeatCost.pull a.graph z q,a.roster.pull z q,pathPull a.path z q⟩

theorem forms (a : TorusCost.Plan src G) (i : Value src (fun s => (u s).val))
    (j : Value src (fun s => (l s).val)) (k : Value src (fun s => (v s).val)) :
    Holds src (fun s => (G s).Forms (u s) (l s) (v s)) := by
  have e := fun d b => (a.endpt d b).atRow id (input src)
  exact (equal (e 2 false u i) (e 0 false l j)).and
    ((equal (e 0 true l j) (e 1 false v k)).and (equal (e 2 true u i) (e 1 true v k)))

theorem Board.ok (a : Board src G code x) (h : 0 < bits)
    (b : Value src (fun s => (t s).val)) (i : Value src (fun s => (u s).val))
    (j : Value src (fun s => (l s).val)) (k : Value src (fun s => (v s).val)) :
    Holds src (fun s => offer (G s) (((G s).family (code s)).candidate h (x s))
      (t s) (u s) (l s) (v s)) := by
  have w := candidate (i₀ := fun s => (u s,t s)) (j₀ := fun s => abKey (l s,t s))
    (l₀ := fun s => bcKey (v s,t s)) a.roster h a.path i b j b (a.graph.count.add k) b
  exact (w.and (forms a.graph i j k)).iff fun _ => by simp only [offer,verified_iff,true_and]
end FccHP.Physical
