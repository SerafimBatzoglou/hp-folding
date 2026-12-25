module

public import HP3D.StripBurstPrices

/-! Short row lookups during replay, with both kinds of exit checked against the complete dictionary. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

structure Sheet where
  n : ℕ
  shift : ℕ
  bits : ℕ
  zero : ℕ
  positive : ℕ

def sideOf (i : ℕ) := decide (175 ≤ i)
def rowOf (i : ℕ) := i % 175

def Sheet.get (a : Sheet) (x : Bool) := if x then a.positive else a.zero

def Sheet.test (t : Bool → List Shape) (i : ℕ) (a : Sheet) :=
  match (t (sideOf i))[rowOf i]? with
  | none => false
  | some s =>
    decide (a.n=s.n ∧ a.shift=s.shift ∧ a.bits=s.bits) &&
      Rate.test t s (sideOf i) false a.zero && Rate.test t s (sideOf i) true a.positive

def Verified (t : Bool → List Shape) (f : ℕ → Sheet) :=
  ∀ i, i<350 → Sheet.test t i (f i) = true

def portion (t : Bool → List Shape) (f : ℕ → Sheet) (n : ℕ) :=
  (List.range 25).all fun j => Sheet.test t (25*n+j) (f (25*n+j))

variable {t : Bool → List Shape} {f : ℕ → Sheet}

theorem verify (e : ∀ n : Fin 14, portion t f n.val) : Verified t f := by
  intro i l
  have g := List.all_eq_true.mp (e ⟨i/25,by omega⟩) (i%25) (List.mem_range.mpr (by omega))
  dsimp only at g
  rwa [show 25*(i/25)+i%25=i by omega] at g

theorem Verified.read (e : Verified t f) {i : ℕ} (l : i<350) (x : Bool) :
    ∃ s, (t (sideOf i))[rowOf i]?=some s ∧ (f i).n=s.n ∧ (f i).shift=s.shift ∧
      (f i).bits=s.bits ∧ Rate t s (sideOf i) x ((f i).get x) := by
  have d := e i l
  unfold Sheet.test at d
  split at d
  · contradiction
  rename_i s es
  simp only [Bool.and_eq_true,decide_eq_true_eq] at d
  refine ⟨s,es,d.1.1.1,d.1.1.2.1,d.1.1.2.2,?_⟩
  cases x
  · exact Rate.tested d.1.2
  exact Rate.tested d.2

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
