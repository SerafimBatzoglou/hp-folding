module

public import FccHP.ValuationRounding

/-! One feasibility output and a fixed array of objective wires. The witness bits are shared by every derived comparison. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

structure Objective (t n m : ℕ) where
  circuit : Circuit t n
  bits : Fin m → Wire t n

namespace Objective
variable (S : Objective t n m)

def bundle : Bundle t n where
  C := S.circuit
  ok := S.circuit.out
  data i := if h : i < m then S.bits ⟨i,h⟩ else S.circuit.out

def value (w : Bits t) := low (S.bundle.digits w) m

def testAt (d : Mode) (R : ℚ) (V i : ℕ) :=
  S.bundle.comparator d (threshold d R V i) m

theorem test_iff (d : Mode) (r : 1 < R) (V i : ℕ) (w : Bits t) :
    (S.testAt d R V i).accept w = true ↔
      S.circuit.accept w = true ∧ d.meets R V i (S.value w) := by
  rw [testAt,Bundle.compare_ok,threshold_ok d r]
  rfl

structure Presents (P : Problem X) (read : Bits t → X) : Prop where
  sound : ∀ w, S.circuit.accept w = true →
    P.valid (read w) = true ∧ P.value (read w) = S.value w
  complete : ∀ x, P.valid x = true → ∃ w, S.circuit.accept w = true ∧ read w = x

def problem (d : Mode) (w : Bits t) (h : S.circuit.accept w = true) :
    Problem (Bits t) := ⟨d,S.circuit.accept,S.value,w,h⟩

theorem presents (d : Mode) (w : Bits t) (h : S.circuit.accept w = true) :
    S.Presents (S.problem d w h) id :=
  ⟨fun _ p => ⟨p,rfl⟩,fun x p => ⟨x,p,rfl⟩⟩

end Objective
end FccHP.Valuation
