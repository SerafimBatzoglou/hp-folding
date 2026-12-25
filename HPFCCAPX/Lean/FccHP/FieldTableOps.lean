module

public import FccHP.PathCostForward

/-! Access to the exact arithmetic tables of a tower level. The semantic inputs may range over different finite fields. -/
@[expose] public section
namespace FccHP.FieldTable
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower QuadraticAlgebra
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}

abbrev size (k : ℕ) := 2^(2^k)
def idOf (L : Level K) (x : L.F) := (L.number.symm x).val

def Element (src : S → Data) (L : ∀ s, Level (k s)) (x : ∀ s, (L s).F) :=
  Value src (fun s => idOf (L s) (x s))

def combine (L : Level K) (b : Bool) (x y : L.F) := if b then x*y else x+y

structure Ops (src : S → Data) (L : ∀ s, Level (k s)) : Prop where
  card : Value src (fun s => size (k s))
  zero : Element src L (fun _ => 0)
  one : Element src L (fun _ => 1)
  mark : Element src L (fun s => (L s).mark)
  apply : ∀ {X : Type} {a : X → Data} (g : X → S), Output a (fun x => src (g x)) →
    ∀ b (u v : ∀ x, (L (g x)).F),
    Element a (fun x => L (g x)) u → Element a (fun x => L (g x)) v →
    Element a (fun x => L (g x)) (fun x => combine (L (g x)) b (u x) (v x))

theorem Ops.pull (p : Ops src L) {w : X → Data} (g : X → S) (u : Output w (fun x => src (g x))) :
    Ops w (fun x => L (g x)) :=
  ⟨reindex p.card g u,reindex p.zero g u,reindex p.one g u,reindex p.mark g u,
    fun f v => p.apply (g ∘ f) (GateTape.post u f v)⟩

end FccHP.FieldTable
