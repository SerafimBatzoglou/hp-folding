module

public import HP3D.RegularBids

/-! No hypothetical bad limit has vanishing column density. Explicit bounds for pair and triple slots on a list of runs. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

def width (m : ℕ) := if 3 ≤ m then columns m else 0

def emitted (l : List ℕ) := (l.map width).sum
def covered (l : List ℕ) := (l.map fun m => min 3 (width m)).sum
def slots (k : ℕ) (l : List ℕ) := (l.map fun m => width m - (k+1)).sum

theorem units (l : List ℕ) :
    total l full = emitted l ∧ total l blocked = covered l := by
  unfold total emitted covered
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih.1,ih.2,add_left_inj]
    by_cases h : 3 ≤ m <;> simp [selected,full,blocked,inside,width,h]

theorem free_pairs (l : List ℕ) : slots 2 l + covered l = emitted l := by
  unfold slots covered emitted
  induction l with
  | nil => simp
  | cons m l ih => simp only [List.map_cons,List.sum_cons]; omega

theorem free_triples (l : List ℕ) : 4*slots 2 l ≤ 3*slots 3 l + emitted l := by
  unfold slots emitted
  induction l with
  | nil => simp
  | cons m l ih => simp only [List.map_cons,List.sum_cons]; omega

theorem enough (l : List ℕ) : excess l ≤ 3*emitted l := by
  unfold excess emitted
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons]
    have : m-2 ≤ 3*width m := by unfold width columns; split_ifs <;> omega
    omega

variable {L : Limit} {χ C : ℝ}

theorem excess_lower (L : Limit) : 1/14 < 1 - L.stats.G - L.stats.R := by
  have h := gr L
  simp only [Limit.stats] at h ⊢
  linarith only [h,L.band,(L.rate_bounds matched).1]

theorem Supply.dense (s : Supply L χ C) : 1/42 < χ := by
  have c : 1-L.stats.G-L.stats.R ≤ 3*χ := by
    apply (residual L).compare (s.all.scale 3)
    intro i h
    cases i with
    | run m =>
      change 3 ≤ m at h
      simp only [E,inside,Pi.smul_apply,smul_eq_mul,full]
      rw [← Nat.cast_ofNat (n:=2),← Nat.cast_sub (by omega : 2 ≤ m)]
      exact_mod_cast (show m-2 ≤ 3*columns m by unfold columns; split <;> omega)
    | _ => simp [E,inside,full]
  linarith only [c,excess_lower L]

theorem Supply.regular (s : Supply L χ C) :
    Regular L (fun a => emitted (sizes 1 a)) χ ∧
    Regular L (fun a => slots 2 (sizes 1 a)) (χ-C) := by
  obtain ⟨e,d⟩ := regular_supply s
  have u : countAll = fun a => (emitted (sizes 1 a):ℝ) := funext fun a => (units _).1
  have v : (fun a => (slots 2 (sizes 1 a):ℝ)) =
      fun a => countAll a - countBlocked a := by
    funext a
    rw [countAll,countBlocked,(units _).1,(units _).2,eq_sub_iff_add_eq]
    exact_mod_cast free_pairs _
  rw [← u,v]
  exact ⟨e,e.sub d⟩

end
end HP3D.Profile.Runs
