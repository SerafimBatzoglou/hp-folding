module

public import FccHP.TableCount

/-! Directed constraint networks with loops, parallel edges and optional visible bits. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {V I A : Type}

structure Network (V I A : Type) where
  left : I → V
  right : I → V
  test : I → A × A → Bit

abbrev Pins (V A : Type) := V → Option (Bit → A)
abbrev Slot (V I A : Type) := (V × (A → Bit)) ⊕ (I × (A × A → Bit))
abbrev Check (I A : Type) := I × Schedule A A

namespace Network
variable (G : Network V I A)

def holds (a : V → A) (i : I) := G.test i (a (G.left i), a (G.right i)) = 1
instance (a : V → A) (i : I) : Decidable (G.holds a i) := by unfold holds; infer_instance

def bad [Fintype I] (a : V → A) := Finset.univ.filter fun i => ¬ G.holds a i

def loc (i : I) : Locations A A (Slot V I A) where
  left x := .inl (G.left i,x)
  right x := .inl (G.right i,x)
  aux x := .inr (i,x)

def extend (a : V → A) : Slot V I A → Bit
  | .inl (v,x) => x (a v)
  | .inr (i,x) => x (a (G.left i), a (G.right i))

def raw (p : Pins V A) : Slot V I A → Slot V I A
  | .inl (v,x) => if (p v).isSome then .inl (v,0) else .inl (v,x)
  | .inr w => .inr w

def convert (p : Pins V A) : Slot V I A → Bit → Bit
  | .inl (v,x), b => match p v with
    | none => b
    | some k => x (k b)
  | .inr _, b => b

def view (p : Pins V A) (r : Slot V I A → Bit) (u : Slot V I A) :=
  convert p u (r (raw p u))

def pin (I : Type) (v : V) : Slot V I A := .inl (v,0)

def lift (p : Pins V A) (a : V → A) (b : V → Bit) : Slot V I A → Bit
  | .inl (v,x) => if (p v).isSome then b v else x (a v)
  | .inr (i,x) => x (a (G.left i), a (G.right i))

end Network

end FccHP.Table
