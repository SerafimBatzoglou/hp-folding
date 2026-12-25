module

public import FccHP.VerifierOutput

/-! The circuit and code constraints share the witness wires, with all addresses explicitly numbered. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

abbrev Vertex (t n : ℕ) := Wire t n ⊕ Cell t (prime t) ⊕ Fin (length t)
abbrev Index (t n : ℕ) :=
  Circuit.Test n ⊕ Start (prime t) ⊕ Step t (prime t) ⊕ End t

def residue (p : ℕ) [NeZero p] : Number (ZMod p) := ⟨p,(order p).symm⟩

def vertices (t n : ℕ) : Number (Vertex t n) :=
  let r := (Number.fin (prime t)).prod ((Number.fin (t+1)).prod (residue (prime t)))
  ((Number.fin t).sum (Number.fin n)).sum (r.sum (Number.fin (length t)))

def indices (t n : ℕ) : Number (Index t n) :=
  let p := Number.fin (prime t)
  let z := residue (prime t)
  ((Number.fin n).sum (Number.fin 1)).sum ((p.prod z).sum
    ((p.prod ((Number.fin t).prod z)).sum ((Number.fin (length t)).prod z)))

def gate : Wire t n → Vertex t n := Sum.inl
def input : Fin t → Vertex t n := gate ∘ Sum.inl
def cell : Cell t (prime t) → Vertex t n := Sum.inr ∘ Sum.inl
def bit : Fin (length t) → Vertex t n := Sum.inr ∘ Sum.inr

variable (C : Circuit t n)

def rule : Index t n → Rule (Vertex t n)
  | .inl i => (C.gate i).map gate
  | .inr (.inl s) => initial cell s
  | .inr (.inr (.inl s)) => advance input cell s
  | .inr (.inr (.inr s)) => emit cell bit s

def network : Net (Vertex t n) (Index t n) (length t) :=
  ⟨vertices t n,indices t n,bit,rule C⟩

theorem separate (a : Vertex t n → Bool) :
    (network C).accepts a ↔
    (∀ i, (C.gate i).Holds (a ∘ gate)) ∧
    a ∘ cell = table (prime t) (a ∘ input) ∧
    a ∘ bit = send (a ∘ input) := by
  constructor
  · intro h
    have e := (rows_iff input cell a).mp
      ⟨fun s => h (.inr (.inl s)), fun s => h (.inr (.inr (.inl s)))⟩
    exact ⟨fun i => h (.inl i),e,(output_iff cell bit a _ e).mp
      (fun s => h (.inr (.inr (.inr s))))⟩
  rintro ⟨ok,e,r⟩ (i|s|s|s)
  · exact ok i
  · exact ((rows_iff input cell a).mpr e).1 s
  · exact ((rows_iff input cell a).mpr e).2 s
  exact (output_iff cell bit a _ e).mpr r s
end FccHP.Verifier
