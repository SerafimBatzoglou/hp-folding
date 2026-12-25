module

public import FccHP.SourceBlock

/-! A formula over old wire labels compiles to one new wire and an exact gate count. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

inductive Form (X : Type) where
  | leaf (x : X)
  | lit (b : Bool)
  | bin (op : Bool → Bool → Bool) (l r : Form X)

namespace Form

def value (v : X → Bool) : Form X → Bool
  | .leaf x => v x
  | .lit x => x
  | .bin o l r => o (value v l) (value v r)

def cost : Form X → ℕ
  | .leaf _ => 0
  | .lit _ => 1
  | .bin _ l r => cost l + cost r + 1

def emit (b : Bank t) (v : X → b.Pin) : Form X → b.Single
  | .leaf x => ⟨b.same,v x⟩
  | .lit x =>
    let g := b.gate b.circuit.out b.circuit.out (fun _ _ => x)
    ⟨g,g.next.circuit.out⟩
  | .bin o l r =>
    let a := emit b v l
    a.merge o (emit a.next (a.keep ∘ v) r)

theorem emit_eq (b : Bank t) (v : X → b.Pin) (f : Form X) (w : Bits t) :
    (emit b v f).answer w = value (b.read w ∘ v) f := by
  induction f generalizing b with
  | leaf x => rfl
  | lit x => exact Valuation.output _ _ _ (fun _ _ => x) _
  | bin op l r ih il =>
    rw [emit,Bank.Single.merge_eq,ih,il,value]
    have e : (emit b v l).next.read w ∘ ((emit b v l).keep ∘ v) = b.read w ∘ v :=
      funext (fun x => (emit b v l).value w (v x))
    rw [e]

theorem emit_size (b : Bank t) (v : X → b.Pin) (f : Form X) :
    (emit b v f).next.n = b.n + f.cost := by
  induction f generalizing b with
  | leaf x => rfl
  | lit x => rfl
  | bin o l r ih il =>
    rw [emit,Bank.Single.merge_n,il,ih,cost]
    omega

end Form

end FccHP.Source
