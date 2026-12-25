module

public import HP3D.StripFlexExpand

/-! A shared index for positive-arc bonuses. Each slot must match an actual typed path and its mask. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

structure Index where
  size : ℕ
  slot : ℕ → ℕ

namespace Index

def audit (e : Index) (n : ℕ) : ℕ → List ℕ → Bool
  | k, [] => decide (k=e.size)
  | k, d::ds =>
    let v := e.slot k
    decide (v/8192=d ∧ v%8192 ∈ words n d) && audit e n (k+1) ds

variable {e : Index} {n b k : ℕ} {ds : List ℕ}

theorem read (a : audit e n b ds) (g : b ≤ k) (h : k<e.size) :
    e.slot k/8192 ∈ ds ∧ e.slot k%8192 ∈ words n (e.slot k/8192) := by
  induction ds generalizing b with
  | nil =>
    simp only [audit,decide_eq_true_eq] at a
    omega
  | cons d ds ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at a
    rcases g.eq_or_lt with rfl|l
    · rw [a.1.1]
      exact ⟨List.mem_cons_self ..,a.1.2⟩
    have r := ih a.2 l
    exact ⟨List.mem_cons_of_mem _ r.1,r.2⟩

def test (t : Bool → List Burst.Shape) (f : ℕ → Index) (p : Bool) (j : ℕ) :=
  match (t p)[j]? with
  | none => false
  | some s => (f j).audit s.n 0 (table s.i)

def Accurate (t : Bool → List Burst.Shape) (f : ℕ → Index) :=
  ∀ p j, j < 113 → test t f p j = true

theorem access {t : Bool → List Burst.Shape} {f : ℕ → Index}
    (h : Accurate t f) {p : Bool} {j : ℕ} {s : Burst.Shape} (l : j<113)
    (m : (t p)[j]?=some s) (a : k<(f j).size) :
    (f j).slot k/8192 ∈ table s.i ∧ (f j).slot k%8192 ∈ words s.n ((f j).slot k/8192) := by
  have c := h p j l
  simp only [test,m] at c
  exact read c (Nat.zero_le _) a

end Index

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
