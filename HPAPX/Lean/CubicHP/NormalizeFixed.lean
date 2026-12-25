module

public import CubicHP.NormalizedRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Instantiate the sole normalization contract with the proved family on all powers. This closes the constructive amplifier. -/
@[expose] public section
namespace CubicHP.Normalize

open Amplify Mix Expansion
variable {D : ℕ} (M : Powers D) (base : 1 < D)
  (big : 5 ≤ D) (spectral : ∀ j, Shrinks (M j) (1/16))

def coin : Numbering Bool := ⟨2,finTwoEquiv.symm⟩
abbrev Ports (D : ℕ) := Combined (Bool × Socket (D*D)) (Fin D)

def numbers (D : ℕ) : Numbering (Ports D) :=
  coin.pair ((coin.pair (sockets (D*D))).pair ((Numbering.fin D).pair (Numbering.fin D)))

abbrev width (D : ℕ) (P : Problem) := D ^ Nat.clog D P.rows

def routed (P : Problem) :=
  forward P (Nat.le_pow_clog base P.rows) (routing M base) (routing_inj M base)

def normal (P : Problem) : PortWalk.System (Fin (width D P)) (Ports D) Triple :=
  mixed (routed M base P).undirected (M (Nat.clog D P.rows))

theorem passes (P : Problem) (yes : P.Sat) : ∃ x, (normal M base P).base.Valid x := by
  obtain ⟨z,hz⟩ := yes
  exact ⟨put P z,mix_valid _ _ _ ((routed M base P).valid _ (valid_forward _ _ _ _ z hz))⟩

variable [NeZero D]

include spectral in
theorem contraction (P : Problem) : (normal M base P).graph.Mixing :=
  mixing _ _ (spectral _)

include big spectral in
theorem charge (P : Problem) (x : Fin (width D P) → Triple) :
    P.rate (back P (Nat.le_pow_clog base P.rows) x) ≤
      24*(D:ℚ)^3 * (normal M base P).base.error x := by
  unfold normal routed
  rw [mix_error,Directed.same_error,forward_rate]
  exact arithmetic P.pos (Nat.le_pow_clog base P.rows) (upper base P.pos) base
    (total_cost P _ _ _ x (all_sizes M base big spectral))

def make (big : 5 ≤ D) (spectral : ∀ j, Shrinks (M j) (1/16)) :
    Normalizer (Ports D) D where
  ports := numbers D
  n := width D
  pos _ := pow_pos (Nat.pos_of_ne_zero (NeZero.ne D)) _
  bound P := upper base P.pos
  system := normal M base
  mixing := contraction M base spectral
  perfect := passes M base
  back P := back P (Nat.le_pow_clog base P.rows)
  charge := charge M base big spectral

instance : NeZero degree := ⟨by decide +kernel⟩

def fixed : Normalizer (Ports degree) degree :=
  make graphs (by decide +kernel) (by decide +kernel) graphs_bound

def amplifier : Amplifier threshold fixed.scale := fixed.amplifier

end CubicHP.Normalize
