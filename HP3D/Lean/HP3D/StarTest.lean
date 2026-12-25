module

public import HP3D.FeeMask
meta import HP3D.FeeMask
import Mathlib.Tactic.Eval

/-! A finite sufficient test for all physical stars. Every table
proposed by eval% is checked in the kernel. -/
@[expose] public section
namespace HP3D.Mask
open Upper FccHP Check

def triangles : List Face := eval% octants.map face

set_option synthInstance.maxSize 8192 in
theorem triangles_eq : triangles = octants.map face := by decide +kernel

def crowns : List (ℕ × ℕ) := eval% Search.compass.map (fun p => (ix p,code (crown p)))

set_option maxHeartbeats 4000000 in
theorem crowns_eq : crowns = Search.compass.map (fun p => (ix p,code (crown p))) := by
  decide +kernel

def credit (o m : ℕ) :=
  (crowns.map fun p => if takeBit m p.1 = 1 then count (o &&& p.2) else 0).sum

def loss (o m : ℕ) := count o + (if count m = 2 then 3 else 0) - credit o m

theorem loss_eq (o m : ℕ) : loss o m = debt o m := by
  rw [loss,credit,crowns_eq,List.map_map]
  rfl

def table (h bad o m : ℕ) := (triangles.map (price h bad o m)).sum
theorem table_eq (h bad o m : ℕ) : table h bad o m = bill h bad o m := by
  rw [table,triangles_eq]; rfl

def choices : List ℕ := eval% (List.range 4096).filter (fun i => count i ≤ 2)

set_option maxHeartbeats 6000000 in
theorem coverage : every 64 fun i => every 64 fun j =>
    decide (count (64*i+j) ≤ 2 → 64*i+j ∈ choices) := by decide +kernel

theorem choice {m : ℕ} (l : m < 4096) (h : count m ≤ 2) : m ∈ choices := by
  have t := coverage
  simp only [every_spec,decide_eq_true_eq] at t
  have e := t (m/64) (by omega) (m%64) (by omega)
  rw [Nat.div_add_mod] at e
  exact e h

def check (o m : ℕ) : Bool :=
  let k := loss o m
  let d := if 0 < k then 1 else 0
  let b := 18432 + 2976*k
  decide (table 0 d o m ≤ b) &&
    decide (table 1 d o m + 4*gain o ≤ b + 4*rebate o + (if 0 < count m then 252 else 0))

def star (o : ℕ) := choices.all fun m => !(m &&& o == m) || check o m

theorem tested (w : Word) (f : Fold w) (x : Site) (h : star (O f x)) :
    check (O f x) (M f x) := by
  have hc : count (M f x) ≤ 2 := by
    rw [M,count_spec (marked_sub _ _),mark_card]
    exact f.marks_le _
  have hm : M f x ∈ choices := choice (code_lt _) hc
  have e := List.all_eq_true.mp h (M f x) hm
  have r : M f x &&& O f x = M f x := code_subset (mark_opp _ _)
  simpa only [r,beq_self_eq_true,Bool.not_true,Bool.false_or] using e

def All : Prop := ∀ o < 4096, star o = true

theorem physical (h : All) : LocalPrice := by
  intro w f x
  have e := tested w f x (h (O f x) (code_lt _))
  have d : loss (O f x) (M f x) = f.loss x := (loss_eq _ _).trans (debt_spec f x)
  have m : count (M f x) = (f.marks x).card :=
    (count_spec (marked_sub _ _)).trans (mark_card _ _)
  simp only [check,d,← show costly f x = if 0 < f.loss x then 1 else 0 from rfl,
    table_eq,Bool.and_eq_true,decide_eq_true_eq,gain_spec,rebate_spec,m] at e
  rw [bill_eq]
  by_cases a : x ∈ f.black
  · have t := load_eq (opp_sub f x) (f.marks x).card
    change load _ _ = (plus (O f x) : ℤ) - minus (O f x) - _ at t
    rw [black_opp f x a] at t
    rw [ite_eq_left a,show tone f x = 1 from ite_eq_left a,t]
    by_cases b : 0 < (f.marks x).card <;> simp only [b,↓reduceIte] at e ⊢ <;> omega
  · rw [ite_eq_right a,show tone f x = 0 from ite_eq_right a]
    omega

theorem upper_bound (h : All) : Halo := of_aggregate (aggregate_of_local (physical h))

theorem after_stars (h : All) (lower : Homogeneous) : ThreeQuarters :=
  two_estimates (upper_bound h) lower

def page (i : ℕ) := every 16 fun j => star (16*i+j)
def chapter (i : ℕ) := every 32 fun j => page (32*i+j)

theorem from_chapters (h : every 8 chapter) : All := by
  simp only [every_spec,chapter,page] at h
  intro o l
  have e := h (o/512) (by omega) (o/16%32) (by omega) (o%16) (by omega)
  rw [show 16*(32*(o/512)+o/16%32)+o%16 = o by omega] at e
  exact e

end HP3D.Mask
