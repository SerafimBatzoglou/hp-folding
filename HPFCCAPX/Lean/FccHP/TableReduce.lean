module

public import FccHP.TableTuple

/-! Alphabet reduction with exact preservation of every designated bit and a fixed loss of 3072. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {V I A : Type}

namespace Network
variable (G : Network V I A) (p : Pins V A)

abbrev Out (V I A : Type) := Slot V I A ⊕ Check I A
abbrev Edges (I A : Type) := Check I A × Fin 4

def reduce : Network (Out V I A) (Edges I A) Symbol := Tuple.graph (G.issue p)

def forward (a : V → A) (b : V → Bit) : Out V I A → Symbol :=
  Tuple.put (G.issue p) (G.lift p a b)

def designated (I A : Type) (v : V) : Out V I A := .inl (pin I v)

def visibleBits (u : Out V I A → Symbol) (v : V) := u (designated I A v) 0

theorem visible_forward (a : V → A) (b : V → Bit) {v : V} {k : Bit → A} (h : p v = some k) :
    visibleBits (G.forward p a b) v = b v := G.visible p a b h

variable [Fintype A] [DecidableEq A]

def backward (d : A) (u : Out V I A → Symbol) := labels p d (Tuple.bit u)

theorem visible_backward (d : A) (u : Out V I A → Symbol) :
    agrees p (backward p d u) (visibleBits u) := labels_agree p d (Tuple.bit u)

theorem reduce_back (d : A) (a : V → A) (b : V → Bit) (ok : agrees p a b) :
    backward p d (G.forward p a b) = a := G.labels_lift p d a b ok

theorem reduce_complete (a : V → A) (b : V → Bit) (ok : agrees p a b) (h : ∀ i, G.holds a i) :
    ∀ i, (G.reduce p).holds (G.forward p a b) i :=
  Tuple.perfect _ _ (G.issue_complete p a b ok h)

variable [Fintype I]

theorem cost (d : A) (u : Out V I A → Symbol) :
    (G.bad (backward p d u)).card * Fintype.card (Schedule A A) ≤
    768 * ((G.reduce p).bad u).card :=
  (G.issue_cost p (Tuple.bit u) d).trans (Nat.mul_le_mul_left 768 (Tuple.loss _ u))

theorem reduce_sound (d : A) (u : Out V I A → Symbol) :
    (G.bad (backward p d u)).card * Fintype.card (Edges I A) ≤
    3072 * ((G.reduce p).bad u).card * Fintype.card I := by
  have h := Nat.mul_le_mul_right (Fintype.card I * 4) (G.cost p d u)
  unfold Edges Check
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

end Network

end FccHP.Table
