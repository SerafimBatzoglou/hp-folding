module

public import FccHP.CompareCostDigit

/-! Generate the exact threshold circuit at any fixed query from the original objective description. -/
@[expose] public section
namespace FccHP.CompareCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation Verifier Layout
open Format (Input)
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {t : S → ℕ} {T : ℕ} {R : ℚ}

def query (R : ℚ) (l : ℕ) (p : Input) :=
  p.obj.testAt p.mode R (p.obj.value p.baseline) l

theorem gates (h : 1 < R) (l : ℕ) :
    Columns Input.pack (fun p => nodes (query R l p)) := by
  have w := GateTape.input
  have u := w.circuit
  have a := single (fun p : Input => seed p.obj.bundle) u.out u.out
    (fun _ _ => constant Input.pack true.toNat)
  have v := single (fun p : Input => finalRow p.obj.bundle p.mode (cutoff p R l) p.m)
    (u.inputs.add (u.gates.add w.width)) u.out (fun x y => lastBit w x y h l)
  exact ((((original u).append a).append (digits h l)).append v).congr
    (fun p => (table p.obj.bundle p.mode (cutoff p R l) p.m).symm)

theorem packet (h : 1 < R) (l : ℕ) :
    Output Input.pack (fun p => GateTape.packet (query R l p)) := by
  have w := GateTape.input
  have u := w.circuit
  have n := (u.gates.add (constant Input.pack 1)).add w.width
  exact pack (C := query R l) u.inputs (n.add (constant Input.pack 1)) (gates h l)
    (u.inputs.add n)

theorem machine (h : 1 < R) (l : ℕ) {L : ℕ} (pos : 0 < L) :
    ∃ f, Fast f ∧ ∀ p : Input, f p.pack =
      GraphTape.encode ((p.obj.testAt p.mode R (p.obj.value p.baseline) l).tests L) := by
  obtain ⟨f,u,e⟩ := GateTape.machine pos
  exact ((packet h l).apply u).congr (fun p => e _ _ (query R l p))

end FccHP.CompareCost
