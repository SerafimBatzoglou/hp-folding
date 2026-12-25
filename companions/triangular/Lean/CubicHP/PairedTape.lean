module

public import CubicHP.MachineCircuit

/-! Use the paired encoding of the pinned machine library with a fixed prefix and variable candidate wires. -/
@[expose] public section
namespace CubicHP.Sim

open Turing Wires Clause Amplify NPComplete.CookLevin
variable {m : ℕ}

def pattern (s : List Bool) (m : ℕ) : Pattern m :=
  (pairBits s []).map Sum.inl ++ List.ofFn Sum.inr

def paired (s : List Bool) (z : Assignment m) := pairBits s (List.ofFn fun i => finTwoEquiv (z i))

theorem paired_bits (s : List Bool) (z : Assignment m) :
    fill (pattern s m) z = paired s z := by
  simp [fill,pattern,paired,bit,pairBits,Function.comp_def,List.map_ofFn]

theorem pair_length (s : List Bool) (z : Assignment m) :
    (paired s z).length = 2*s.length+1+m := by
  rw [paired,pairBits_length,List.length_ofFn]

namespace Enumeration
open Polynomial
variable {M : Computer} (E : Enumeration M)

noncomputable def quadratic : Polynomial ℕ :=
  (X+1)*((C E.states.length + (2*X+1)*3)*C (1+E.keys.length*4))

theorem decision_cost (start : Fin m) (p : Pattern m) (t : ℕ) :
    (E.decision start p t).gates ≤ E.quadratic.eval t := by
  have h := E.gates start p (.inr (head 0,some true)) t
  simpa [decision,quadratic,layerCost] using h

theorem decision_pair (start : Fin m) (s : List Bool) {t : ℕ} (z : Assignment m)
    {y : Bool} (h : MachineOutputsInTime M.M (tapeSymbols (paired s z))
      (tapeSymbols (Computability.encodeBool y)) t) :
    (E.decision start (pattern s m) t).run z = y :=
  E.decides _ _ z (by rwa [paired_bits])

end Enumeration

end CubicHP.Sim
