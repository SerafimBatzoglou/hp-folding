module

public import FccHP.MixLazy
public import FccHP.ExpanderPrime

/-! Combine arbitrary original and equality port systems with the global expander.
Two tag bits choose the family, one the direction and one whether to move. -/
@[expose] public section
namespace FccHP.Mix
open Expander
abbrev Ports (I : Type) := Bool × Bool × Bool × Bool × I

variable {X I : Type}

def regular (G P Q : Equiv.Perm (X × I)) : Equiv.Perm (X × Ports I) :=
  stay (turn (blend (blend G G) (blend P Q)))

theorem regular_inv (G P Q : Equiv.Perm (X × I)) : Function.Involutive (regular G P Q) :=
  stay_inv (twice _)

variable [Fintype X] [Fintype I] [Nonempty I]

theorem regular_rate {G : Equiv.Perm (X × I)} {b : ℚ} (pos : 0 < b)
    (h : Bound G b) (P Q : Equiv.Perm (X × I)) :
    Contracts (regular G P Q) (1-1/(8*b)) := by
  have s : Bound (blend G G) b := by
    intro f m
    rw [gap_blend,show (gap G f + gap G f)/2 = gap G f by ring]
    exact h f m
  rw [show (8:ℚ)*b = 4*(2*b) by ring]
  exact contraction (by positivity) (enhance pos.le s (blend P Q))

abbrev base := 449^8
abbrev degree := base * 449^4

def global (n : ℕ) := allSizes (by decide : 1 < base) sequence n

theorem global_gap {n : ℕ} (hn : 0 < n) : Bound (global n) (4*base) := by
  let : Fact (Nat.Prime 449) := ⟨prime449⟩
  exact orders (by decide : 1 < base) (by decide : 0 < 449^4)
    (P := sequence) (tower_contracts (q := 449) (seed_contracts (by decide))) hn

def factor : ℚ := 1-1/(32*base)

theorem factor_range : 0 < factor ∧ factor < 1 := by
  norm_num [factor,base]

theorem mixing {n : ℕ} (hn : 0 < n) (P Q : Equiv.Perm (Fin n × Fin degree)) :
    Contracts (regular (global n) P Q) factor := by
  unfold factor
  rw [show (32:ℚ)*base = 8*(4*base) by ring]
  exact regular_rate (by unfold base; positivity) (global_gap hn) P Q

end FccHP.Mix
