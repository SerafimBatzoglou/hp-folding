module

public import FccHP.EffectiveArithmetic

/-! The denominator of any positive representative suffices as the search limit. -/
@[expose] public section
namespace FccHP.Effective
open Threshold
variable {X : Type} [Primcodable X] {b : ℕ}

open Primrec

abbrev Breaks := ℕ → Fr

def fits (f : Breaks) (x : Fr) (i : ℕ) := le x (f i)
instance (f : Breaks) (x : Fr) (i : ℕ) : Decidable (fits f x i) := by unfold fits; infer_instance

def find (f : Breaks) (x : Fr) := Nat.findGreatest (fits f x) x.2

theorem find_pr {f : Breaks} (p : Primrec f) : Primrec (find f) :=
  nat_findGreatest (p := fits f) snd (le_pr.comp fst (p.comp snd))

def Represents (f : Breaks) (s : Ladder) := ∀ i, Rep (f i) (s.edge i)

variable {x : Fr} {u : ℚ} {f : Breaks} {s : Ladder}

theorem last_small (h : Rep x u) (p : 0 < u) : small x.2 < u := by
  have q : 0 < (x.1:ℚ) := (div_pos_iff_of_pos_right h.pos).mp (show 0 < val x by rwa [h.2])
  have l : 1 ≤ x.1 := by exact_mod_cast (show 0 < x.1 by exact_mod_cast q)
  have z : 1/(x.2:ℚ) ≤ u := by
    rw [← h.2,val]
    exact div_le_div_of_nonneg_right (by exact_mod_cast l) h.pos.le
  exact lt_of_lt_of_le (one_div_lt_one_div_of_lt h.pos
    (by exact_mod_cast Nat.lt_two_pow_self (n := x.2))) z

theorem band {x : Fr} (h : Rep x u) (p : 0 < u) (hf : Represents f s) (upper : u ≤ s.edge 0) :
    s.band u (find f x) := by
  have g : fits f x 0 := (h.le_iff (hf 0)).mpr upper
  have b := Nat.findGreatest_le (P := fits f x) x.2
  change find f x ≤ x.2 at b
  refine ⟨?_,(h.le_iff (hf _)).mp (Nat.findGreatest_spec (Nat.zero_le _) g)⟩
  rcases b.eq_or_lt with e|lt
  · rw [e]
    exact (s.bound _).trans_lt (last_small h p)
  apply lt_of_not_ge
  intro y
  exact Nat.findGreatest_is_greatest (P := fits f x)
    (k := find f x+1) (Nat.lt_succ_self _) lt ((h.le_iff (hf _)).mpr y)

end FccHP.Effective
