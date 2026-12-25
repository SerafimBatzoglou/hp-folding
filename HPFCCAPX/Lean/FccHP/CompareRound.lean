module

public import FccHP.CompareCompression

/-! The actual recovered assignment is valid for the distance update. No estimate on intermediate tests is assumed. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

variable (S : Source V A m N)

variable [DecidableEq V] [DecidableEq A] [Fintype A]
    (H : Channel A) (M : Menu A) (u : Nodes A m N t → Table.Symbol)

abbrev indexed (J B : Type) [Fintype J] [Fintype B] [DecidableEq B] :
    Fintype (Table.Network.Edges J B) := inferInstance

instance arcsInst : Fintype (Arcs A m N t) := indexed (Tests m N t) (Alphabet A t)

def unpack : Assignment A m N t :=
  Table.Network.backward (pins A m N t H) (tag H t 0) u

def recover := previous S M (unpack H u)

theorem visible_bits (pos : 0 < t) : raw H (unpack H u) = readout u := by
  funext j
  have h : unpack H u (.inr j) = tag H t (readout u j) :=
    Table.Network.visible_backward (pins A m N t H) (tag H t 0) u (.inr j) (tag H t) rfl
  rw [raw,h,tagged H pos]

theorem compressed_cost (pos : 0 < t) (h : 0 < N) (le : N ≤ m) :
    rate (network S H t) (unpack H u) ≤ 3072 * rate (compressed S H t) u := by
  let : Nonempty (Tests m N t) := Fintype.card_pos_iff.mp (weights pos h le).1
  exact compress_rate (network S H t) (pins A m N t H) (tag H t 0) u

theorem round [Fintype V] (h : 0 < N) (le : N ≤ m) (large : target (Fintype.card A) ≤ t)
    {a : ℚ} (ha : 0 ≤ a) (c : Word N)
    (old : a * diff c (bits S (recover S H M u)) ≤ rate S.graph (recover S H M u)) :
    next t a * diff c (readout u) ≤ rate (compressed S H t) u := by
  have pos := (target_positive _).trans_le large
  rw [← visible_bits H u pos]
  exact transfer S H M (unpack H u) h le large ha (rate_nn _ _) c old
    (compressed_cost S H u pos h le)

end FccHP.Compare
