module

public import FccHP.PhysicalFixed

/-! Handle families of finite tables with computed indices, allowing further indexed calculations after the table choice. -/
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

structure Pick (src : S → Data) (f : S → D) : Prop where
  get : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
    Fixed r (fun x => f (g x))

variable {f : S → D} {t : S → E}

theorem Pick.current (p : Pick src f) : Fixed src f := p.get id (input _)

theorem Pick.pull (p : Pick src f) {r : X → Data} (g : X → S) (u : Output r (fun x => src (g x))) :
    Pick r (fun x => f (g x)) := ⟨fun a b => p.get _ (GateTape.post u a b)⟩

theorem Pick.map (p : Pick src f) (h : D → E) : Pick src (fun s => h (f s)) :=
  ⟨fun g u => (p.get g u).map h⟩

theorem Pick.pair (p : Pick src f) (q : Pick src t) :
    Pick src (fun s => (f s,t s)) :=
  ⟨fun g u => (p.get g u).pair (q.get g u)⟩

theorem Pick.vector {y : S → Bits N} (p : WordPrint.Digits src y) : Pick src y :=
  ⟨fun g u => Fixed.vector (fun i => reindex (p i) g u)⟩

theorem switch {H : S → Prop} [DecidablePred H] (p : Value src (fun s => flag (H s)))
    (q : Fixed (fun x : Subtype H => src x.val) (fun x => f x.val))
    (r : Fixed (fun x : {s // ¬ H s} => src x.val) (fun x => f x.val)) :
    Fixed src f := by
  constructor
  intro w h
  exact RecoverCost.branch p
    (q.run (fun y x => w y x.val) (fun d => GateTape.post (h d) Subtype.val (input _)))
    (r.run (fun y x => w y x.val) (fun d => GateTape.post (h d) Subtype.val (input _)))
end FccHP.Physical
