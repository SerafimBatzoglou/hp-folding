module

public import HP3D.LongDouble

/-! Explicit approach tracks and a donor edge for every possible representative consumed on an ascent. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

namespace Style

def offset (c : Style) (y : ℤ) : ℤ := if c = .center ∧ y = 3 then -1 else 0

def height (c : Style) (p : ℤ) := (c.high-p).toNat

def line (c : Style) (x p : ℤ) : Set Cell := {v |
  v 0=x ∧ p ≤ v 1 ∧ v 1 ≤ c.high ∧ v 2 = c.offset (v 1)}

def climb (c : Style) (x p : ℤ) (i : ℕ) := pt x (p+i) (c.offset (p+i))

theorem levels (c : Style) : 2 ≤ c.high ∧ c.high ≤ 3 := by
  match c with
  | .down | .center | .up | .double false | .double true => decide

theorem short (c : Style) {p : ℤ} (a : 0 ≤ p) : c.height p ≤ 3 := by
  have := c.levels
  unfold height
  omega

theorem approach (c : Style) {p : ℤ} (a : p ≤ 2) (x : ℤ) :
    Trace (c.line x p) (pt x p 0) (c.dock x) (c.height p) (c.climb x p) := by
  have := c.levels
  have t : p+c.height p = c.high := by unfold height; omega
  refine ⟨by simp [climb,offset,show p ≠ 3 by omega],?_,?_,?_⟩
  · rw [climb,t,dock,offset]
    by_cases e : c = .center
    · subst c; rfl
    simp [e]
  · intro i d
    simp [line,climb]
    omega
  intro i e
  have b : p+(i:ℤ) ≠ 3 := by omega
  simp only [climb,offset,b,and_false,ite_false,Nat.cast_add,Nat.cast_one,← add_assoc]
  split <;> simp [step_delta] <;> decide

theorem ascend_edge (c : Style) {p : ℤ} (a : 0 ≤ p) (x : ℤ) (i : ℕ)
    (l : 2 ≤ i) (r : i ≤ c.height p) :
    Step (c.climb x p i) (pt x 2 (Face.sign c.plus)) := by
  have := c.levels
  unfold height at r
  rcases show p+(i:ℤ) = 2 ∨ p+(i:ℤ) = 3 by omega with h|h
  · rw [climb,h]
    cases c.plus <;> simp [offset,Face.sign,step_delta] <;> decide
  rw [climb,h]
  match c with
  | .down | .up | .double false => simp [high,Face.rise] at r; omega
  | .center | .double true => simp [offset,Face.sign,plus,step_delta]; decide

theorem edge_payment {a b : Cell} {D : Finset Site} (e : Step a b) (u : site b ∈ D) :
    1 ≤ links {site a} D := by
  have h : links {site a} {site b} = 1 := by
    rw [links_sum,sum_singleton,sum_singleton,ite_eq_left (show Adj (site a) (site b) from e)]
  exact h.ge.trans (links_mono (Finset.Subset.refl _) (singleton_subset_iff.mpr u))

theorem ascend (c : Style) {x p : ℤ} (hx : x=0 ∨ x=1) (a : 0 ≤ p ∧ p ≤ 2)
    {τ : ℕ → Prop} {l : ℕ} (h : Loss τ (c.height p) l) (extra : Bool) :
    Prize τ (c.bank extra) (c.line x p) (pt x p 0) (c.dock x) (c.height p) 3 l := by
  have t := c.approach a.2 x
  have j : Simple (c.climb x p) (c.height p) := by
    intro i _ k _ e
    have := congrFun e 1
    simp [climb] at this
    exact this
  have s := (steps_any (c.climb x p) _).mono (c.short a.1)
  rcases h with rfl|⟨rfl,i,b,d,z⟩
  · exact ⟨∅,_,t,j,s,Nat.zero_le _,by simp⟩
  have v : Face.donor x (Face.sign c.plus) ∈ c.bank extra := by
    rcases hx with rfl|rfl <;> simp [bank,Face.donors]
  have u := edge_payment (c.ascend_edge a.1 x i b d) v
  refine ⟨{site (c.climb x p i)},_,t,j,s,?_,?_⟩
  · omega
  intro m e
  exact ⟨i,d,z,(mem_singleton.mp e).symm⟩

end Style

end Long

end HP3D.Profile.Runs.Returns
