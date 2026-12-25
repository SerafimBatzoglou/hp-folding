module

public import FccHP.MotionFixed

/-! Dispatch the full tag, and realize the resulting permutation on a single binary string containing two unary indices and a graph. -/
@[expose] public section
namespace FccHP.Motion
open Program Mix Normalize
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree}

theorem move (p : Graph src B) (v : Value src (fun s => (z s).val))
    {a : S → Tags} (r : Code src Number.tags a) :
    HighCost src B (fun s => Normalize.motion (B s).src (z s,a s)) := by
  have w := fixedTag (z := z) p v
  exact ⟨r.lookup (fun i s => (Normalize.motion (B s).src (z s,i)).1.val) (fun i => (w i).1),
    r.lookup (fun i s => (Number.tags.id (Normalize.motion (B s).src (z s,i)).2).val)
      (fun i => (w i).2)⟩

def pack {n : ℕ} (A : System n) (y : High A.tests n) :=
  Format.unaries y.1.val ++ (Format.unaries (Number.tags.id y.2).val ++ GraphTape.encode A)

def reply {n m : ℕ} (y : High m n) :=
  endpoint y.1.val (Number.tags.id y.2).val

structure Request where
  size : ℕ
  graph : System size
  edge : High graph.tests size

theorem machine :
    ∃ f, Fast f ∧ ∀ n (A : System n) (y : High A.tests n),
      f (pack A y) = reply (Normalize.motion A.src y) := by
  let u := fun s : Request => pack s.graph s.edge
  have g : Graph u Request.graph := (Program.input u).strip.strip.congr fun s => by
    simp only [u,pack,Keep.strip_ok]
  have x : Value u (fun s => s.edge.1.val) :=
    ((Program.input u).field 0).congr fun _ => Port.head _ _
  have d : Code u Number.tags (fun s => s.edge.2) :=
    ((Program.input u).field 1).congr fun _ => (Port.tail _ 0 _).trans (Port.head _ _)
  obtain ⟨a,b⟩ := move (z := fun s => s.edge.1) g x d
  obtain ⟨f,h,e⟩ := a.endpoint b
  exact ⟨f,h,fun n A y => e ⟨n,A,y⟩⟩

end FccHP.Motion
