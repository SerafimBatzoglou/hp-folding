module

public import FccHP.ExpanderSmall
public import FccHP.ExpanderTower
public import Mathlib.Algebra.Field.ZMod

/-! Fix a single prime for the entire reduction. All field elements,
vectors, vertices and ports have explicit numberings. -/
@[expose] public section
namespace FccHP.Expander
variable {q : ℕ} [Fact q.Prime]

def vectorId (q : ℕ) [NeZero q] : Space (ZMod q) ≃ Fin (q^8) :=
  ((Equiv.refl (Fin 8)).arrowCongr (ZMod.finEquiv q).toEquiv.symm).trans finFunctionFinEquiv

def portId (q : ℕ) [NeZero q] : ZMod q × ZMod q ≃ Fin (q*q) :=
  let a := (ZMod.finEquiv q).toEquiv.symm
  (a.prodCongr a).trans finProdFinEquiv

def seed (q : ℕ) [Fact q.Prime] : Seed q :=
  rename (vectorId q) (portId q) (small (ZMod q))

theorem seed_contracts (large : 448 ≤ q) : Contracts (seed q) (1/64) :=
  rename_contracts _ _ (small_contracts (by rwa [ZMod.card]))

set_option maxRecDepth 4096 in
theorem prime449 : Nat.Prime 449 := by decide

local instance : Fact (Nat.Prime 449) := ⟨prime449⟩

def sequence : Powers (449^8) (449^4) := tower (seed 449)

theorem sequence_cuts (t : ℕ) : Cuts (sequence t) :=
  tower_cuts (q := 449) (by decide) (seed_contracts (by decide)) t

end FccHP.Expander
