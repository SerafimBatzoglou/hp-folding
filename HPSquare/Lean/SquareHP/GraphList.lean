module

public import SquareHP.Triangles

/-! Deterministic graph-to-square conversion with an explicit
    edge packing extracted from any unrestricted fold. -/
@[expose] public section
namespace SquareHP.Bridge
open Rails Rails.TripleList
variable {g : ℕ} (G : CubicHP.Graph g) (pos : 0 < g)

def matching (p : 0 < g) := input (triangles G) p
def target (p : 0 < g) := (matching G p).word
def read (p : 0 < g) (f : Fold (target G p)) :=
  unpack (triangles G) p ((matching G p).decode f)

variable (f : Fold (target G pos))

theorem packing : G.Packing (read G pos f) :=
  to_packing pos (triangle_mem G) ((matching G pos).quality f).1

theorem recovery {a d : ℕ} (deg : G.degreeBound 36)
    (big : d ≤ g) (allow : a ≤ 2) (near : Approx f a d)
    {P : Finset (Triple g)} (h : G.Packing P) :
    d*(g-(read G pos f).card) ≤ 10^18*(g+d*(g-P.card)) := by
  have sz : (matching G pos).s.m ≤ 1296*(matching G pos).s.q :=
    max_le (show g ≤ 1296*g by omega) (sparse G deg)
  obtain ⟨M,m,e⟩ := of_packing pos (triangle_mem G) h
  have pad := one_pad _ pos ((matching G pos).quality f).1
  rw [← e]
  exact Instance.sparse_loss (A := matching G pos) near m sz big allow pad

end SquareHP.Bridge
