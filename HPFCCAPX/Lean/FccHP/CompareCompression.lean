module

public import FccHP.CompareTransfer

/-! The fixed alphabet output uses the earlier four-query reduction on the combined tests. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

open Table.Network

theorem compress_rate [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]
    (G : Table.Network X I A) (p : Table.Pins X A) (d : A) (u : Out X I A → Table.Symbol) :
    rate G (backward p d u) ≤ 3072 * rate (G.reduce p) u := by
  rw [rate,rate,← mul_div_assoc,div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast G.reduce_sound p d u

abbrev Alphabet (A : Type) (t : ℕ) := Report Tags A t
abbrev Nodes (A : Type) (m N t : ℕ) := Out (Node m N) (Tests m N t) (Alphabet A t)
abbrev Arcs (A : Type) (m N t : ℕ) := Edges (Tests m N t) (Alphabet A t)

variable (S : Source V A m N) [DecidableEq V] [DecidableEq A] (H : Channel A)

def compressed (t : ℕ) : Table.Network (Nodes A m N t) (Arcs A m N t) Table.Symbol :=
  (network S H t).reduce (pins A m N t H)

def lift (t : ℕ) (f : V → A) : Nodes A m N t → Table.Symbol :=
  (network S H t).forward (pins A m N t H) (honest S H t f) (visible S f)

def address (A : Type) (m N t : ℕ) (j : Fin N) : Nodes A m N t :=
  designated (Tests m N t) (Alphabet A t) (.inr j)

def readout (u : Nodes A m N t → Table.Symbol) : Word N := fun j => u (address A m N t j) 0

theorem read_lift (t : ℕ) (f : V → A) :
    readout (lift S H t f) = bits S f := by
  funext j
  exact visible_forward (network S H t) (pins A m N t H) (honest S H t f) (visible S f)
    (v := .inr j) (k := tag H t) rfl

variable [Fintype A]

theorem lift_ok (pos : 0 < t) (f : V → A) (h : ∀ i, S.graph.holds f i) :
    ∀ i, (compressed S H t).holds (lift S H t f) i :=
  reduce_complete _ _ _ _ (legal S H t f) (extend S H pos f h)

end FccHP.Compare
