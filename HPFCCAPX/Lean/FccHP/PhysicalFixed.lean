module

public import FccHP.ProbeCostReadback

/-! Dispatch on finite packet data at a fixed precision. The selected transducer can use the entire input. -/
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

structure Fixed (src : S → Data) (f : S → D) : Prop where
  run : ∀ w : D → S → Data, (∀ d, Output src (w d)) → Output src (fun s => w (f s) s)

variable {f : S → D} {t : S → E}

theorem Fixed.map (p : Fixed src f) (g : D → E) : Fixed src (fun s => g (f s)) :=
  ⟨fun w h => p.run (fun d => w (g d)) (fun d => h (g d))⟩

theorem Fixed.pair (p : Fixed src f) (q : Fixed src t) :
    Fixed src (fun s => (f s,t s)) :=
  ⟨fun w h => p.run (fun d s => w (d,t s) s)
    (fun d => q.run (fun e => w (d,e)) (fun e => h (d,e)))⟩

theorem Fixed.congr (p : Fixed src f) (g : S → D) (h : ∀ s, f s = g s) :
    Fixed src g := (funext h) ▸ p

theorem Fixed.value (p : Fixed src f) (w : D → S → ℕ) (h : ∀ d, Value src (w d)) :
    Value src (fun s => w (f s) s) :=
  p.run (fun d s => unaries (w d s)) (fun d => h d)

theorem Fixed.vector {y : S → Bits N} (p : WordPrint.Digits src y) : Fixed src y :=
  ⟨fun w => WordPrint.choose p w⟩

theorem fixed (src : S → Data) (x : D) : Fixed src (fun _ => x) :=
  ⟨fun _ h => h x⟩
end FccHP.Physical
