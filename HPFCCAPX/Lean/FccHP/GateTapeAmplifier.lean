module

public import FccHP.GateTapeCircuit

/-! One total transducer from dimensioned circuit bits to the exact amplified graph used for witness recovery. -/
@[expose] public section
namespace FccHP.GateTape
open Port (endpoint Fast)
open Program Series NPComplete.CookLevin Verifier
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}

structure Instance where
  inputs : ℕ
  gates : ℕ
  circuit : Circuit inputs gates

def source (x : Instance) := packet x.circuit

theorem machine {L : ℕ} (pos : 0 < L) :
    ∃ f, Fast f ∧ ∀ t n (C : Circuit t n),
      f (packet C) = GraphTape.encode (C.tests L) := by
  obtain ⟨f,h,e⟩ := (plan Instance.circuit (Program.input source)).amplify pos
  exact ⟨f,h,fun t n C => e ⟨t,n,C⟩⟩

theorem tester {L : ℕ} (big : Compare.target 16 ≤ L) :
    ∃ f, Fast f ∧ ∀ t n (C : Circuit t n), 0 < t →
      f (packet C) = GraphTape.encode (Materialize.amplify C.source L) ∧
      Protect.Tester (C.tests L).checks (C.tests L).inputs C.accept L := by
  obtain ⟨f,h,e⟩ := machine ((Compare.target_positive _).trans_le big)
  refine ⟨f,h,fun t n C pos => ⟨?_,C.tester pos big⟩⟩
  rw [Materialize.amplify_eq]
  exact e t n C

end FccHP.GateTape
