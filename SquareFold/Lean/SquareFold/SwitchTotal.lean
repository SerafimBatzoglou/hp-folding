module

public import SquareFold.SwitchPair
public import Mathlib.Tactic.Linarith

/-! Aggregate over arbitrary lists of nonempty runs. Every pair of
flagged ends retains a surplus of one in half-contact units. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

theorem tally_mul_left (L : List α) (a : ℤ) (f : α → ℤ) :
    tally L (fun x => a*f x) = a*tally L f := by
  induction L with
  | nil => exact (mul_zero a).symm
  | cons x L ih =>
    change a*f x+tally L (fun y => a*f y) = a*(f x+tally L f)
    rw [ih,mul_add]

theorem tally_mul_right (L : List α) (a : ℤ) (f : α → ℤ) :
    tally L (fun x => f x*a) = tally L f*a := by
  simp only [mul_comm _ a,tally_mul_left]

theorem tally_mono {L : List α} {f g : α → ℤ} (h : ∀ x ∈ L, f x ≤ g x) :
    tally L f ≤ tally L g := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    exact add_le_add (h _ List.mem_cons_self) (ih fun y j => h _ (List.mem_cons_of_mem _ j))

def cross (A : List α) (B : List β) (f : α → β → ℤ) :=
  tally A (fun a => tally B (f a))

theorem cross_mul (A : List α) (B : List β) (f : α → ℤ) (g : β → ℤ) :
    cross A B (fun x y => f x*g y) = tally A f*tally B g := by
  unfold cross
  simp only [tally_mul_left,tally_mul_right]

theorem cross_add (A : List α) (B : List β) (f g : α → β → ℤ) :
    cross A B (fun x y => f x y+g x y) = cross A B f + cross A B g := by
  unfold cross
  simp only [tally_add]

structure Run where
  singles : List Bool
  flag : Bool
  pos : 0 < singles.length

def bit (r : Run) : ℤ := if r.flag then 1 else 0
def flags (A : List Run) := tally A bit

def misses (u : Bool) (x y : Run) :=
  losses u x.flag x.singles.length y.singles 0 + losses (!u) y.flag y.singles.length x.singles 0

def refunds (u : Bool) (x y : Run) :=
  rebate u x.singles y.singles + recovery u x.flag y.flag x.singles.length y.singles.length

theorem comparison (u : Bool) (x y : Run) :
    misses u x y + bit x*bit y ≤ refunds u x y := by
  have e : bit x*bit y = shared x.flag y.flag := by
    unfold bit shared
    cases x.flag <;> cases y.flag <;> decide
  rw [e]
  exact run_pair u _ _ x.pos y.pos

theorem all_runs (u : Bool) (A B : List Run) :
    cross A B (misses u) + flags A * flags B ≤ cross A B (refunds u) := by
  rw [flags,flags,← cross_mul,← cross_add]
  exact tally_mono fun _ _ => tally_mono fun _ _ => comparison _ _ _

theorem flags_nonneg (A : List Run) : 0 ≤ flags A :=
  tally_lower fun x _ => by unfold bit; split <;> decide

def target (a b L : ℤ) := 2*a*(L+2*b) - 4*b^2

def projected (u : Bool) (A B : List Run) (a b L : ℤ) :=
  target a b L - cross A B (misses u) + cross A B (refunds u)

theorem projected_bound (u : Bool) (A B : List Run) (a b L : ℤ) :
    target a b L + flags A*flags B ≤ projected u A B a b L := by
  have := all_runs u A B
  unfold projected
  omega

end SquareFold.Alignment
