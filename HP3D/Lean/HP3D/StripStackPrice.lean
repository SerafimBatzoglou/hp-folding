module

public import HP3D.StripRecipes

/-! For each interval of zero-run lengths check the shortest available space and the largest required payment. Every stack used for a tail residue must include layer 42. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

def size : List ℕ → ℕ
  | [] => 0
  | j::l => span j+size l

def next (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | j::_ => cross i j

def gross : List ℕ → ℕ
  | [] => 0
  | j::l => pay j+next j l+gross l

def enough (a b : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧ l.length%2=0 ∧ size l + 29 ≤ a ∧
  920 * size l + 720 + stripGain (b+1) ≤ 200 * gross l ∧ (569 ≤ b → 42 ∈ l)

instance (a b : ℕ) (l : List ℕ) : Decidable (enough a b l) := by
  unfold enough
  infer_instance

def verify : ℕ → List (ℕ × List ℕ) → Bool
  | a, [] => decide (665 ≤ a)
  | a, (b,l)::r => decide (enough a b l) && verify (b+1) r

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem checked : verify 144 recipes = true := by decide +kernel

theorem monotone_gain {m n : ℕ} (h : m ≤ n) : stripGain m ≤ stripGain n := by
  unfold stripGain
  gcongr

theorem base {a z : ℕ} {r : List (ℕ × List ℕ)} (h : verify a r)
    (f : a ≤ z) (g : z ≤ 664) : ∃ l, enough z z l := by
  induction r generalizing a with
  | nil => simp only [verify,decide_eq_true_eq] at h; omega
  | cons e t ih =>
    obtain ⟨b,l⟩ := e
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases p : z ≤ b
    · obtain ⟨d,q,x,y,v⟩ := h.1
      have := monotone_gain (Nat.add_le_add_right p 1)
      exact ⟨l,d,q,x.trans f,by omega,fun k => v (k.trans p)⟩
    exact ih h.2 (by omega)

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
