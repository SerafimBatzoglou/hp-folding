module

public import FccHP.IteratePolynomial
public import FccHP.ProtectFamily

/-! Use two four-bit symbols per test, including repeated names and arbitrary designated bit readings. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

open Test.Symbols Protect
variable {l : ℕ}

def flag : Table.Bit ≃ Bool := (ZMod.finEquiv 2).toEquiv.symm.trans finTwoEquiv

def booleans (N : ℕ) : Normalize.Word N ≃ Bits N :=
  (Equiv.refl (Fin N)).arrowCongr flag

theorem distance (f g : Normalize.Word N) :
    diff f g = (hammingDist (booleans N f) (booleans N g) : ℚ) / N := by
  rw [diff_fraction,Fintype.card_fin,hammingDist]
  simp [booleans]

namespace System

abbrev Alph (B : System N) (_ : Fin B.vars) := Table.Symbol

def codec (B : System N) : Codec B.Alph 4 where
  read _ p := (booleans 4).symm p
  put _ u := booleans 4 u
  law _ u := (booleans 4).symm_apply_apply u

def checks (B : System N) : Checks B.Alph B.tests 2 where
  name i j := if j = 0 then B.src.graph.left i else B.src.graph.right i
  accepts i p := decide (B.src.graph.test i (p 0,p 1) = 1)

def inputs (B : System (length l)) : Inputs B.Alph l where
  position := B.src.atInput
  bit j a := flag (B.src.read j a)

theorem agrees (B : System (length l)) (u : B.Labeling) :
    view B.inputs u = booleans _ (B.read u) := rfl

theorem passes (B : System N) (u : B.Labeling) (i : Fin B.tests) :
    accepted B.checks u i = true ↔ B.src.graph.holds u i := by
  simp [accepted,checks,Table.Network.holds]

theorem failures (B : System N) (u : B.Labeling) :
    violations B.checks u = B.src.graph.bad u := by
  ext i
  simp [violations,Table.Network.bad,passes]

end System
end FccHP.Iterate
