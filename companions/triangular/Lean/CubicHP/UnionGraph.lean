module

public import CubicHP.ComponentMass
public import Mathlib.Data.Nat.Pairing

/-! Disjoint union of a family of balanced tripartite graphs. A
    bijection numbers the edges and a component index tags the vertices. -/
@[expose] public section
namespace CubicHP.Threshold

structure Bundle (I : Type) (n : I → ℕ) (g : ℕ) where
  graph : ∀ i, Graph (n i)
  number : (Σ i, Fin (n i)) ≃ Fin g
  label : I → ℕ
  distinct : Function.Injective label

namespace Bundle
variable {I : Type} {n : I → ℕ} {g : ℕ} (B : Bundle I n g)
def edge (i : I) (e : Fin (n i)) := B.number ⟨i,e⟩

theorem edge_index {i j : I} {e : Fin (n i)} {d : Fin (n j)} (h : B.edge i e = B.edge j d) :
    i = j := congrArg Sigma.fst (B.number.injective h)

theorem edge_inj (i : I) : Function.Injective (B.edge i) := by
  intro e d h
  exact eq_of_heq (Sigma.mk.inj (B.number.injective h)).2

theorem every (e : Fin g) : ∃ i d, B.edge i d = e := by
  obtain ⟨⟨i,d⟩,h⟩ := B.number.surjective e
  exact ⟨i,d,h⟩

def mark (i : I) := Nat.pair (B.label i)
def ends (f : ∀ i, Fin (n i) → ℕ × ℕ) (e : Fin g) :=
  let k := B.number.symm e
  ((B.mark k.1) (f k.1 k.2).1,(B.mark k.1) (f k.1 k.2).2)

theorem ends_edge (f : ∀ i, Fin (n i) → ℕ × ℕ) (i : I) (e : Fin (n i)) :
    B.ends f (B.edge i e) = (B.mark i (f i e).1,B.mark i (f i e).2) := by
  unfold ends edge
  rw [Equiv.symm_apply_apply]

theorem marked {i j : I} {x y : ℕ} (e : B.mark i x = B.mark j y) : i = j ∧ x = y :=
  ⟨B.distinct (Nat.pair_eq_pair.mp e).1,(Nat.pair_eq_pair.mp e).2⟩

theorem ends_inj {f : ∀ i, Fin (n i) → ℕ × ℕ} (inj : ∀ i, Function.Injective (f i)) :
    Function.Injective (B.ends f) := by
  intro a b
  obtain ⟨i,e,rfl⟩ := B.every a
  obtain ⟨j,d,rfl⟩ := B.every b
  rw [ends_edge,ends_edge,Prod.mk.injEq]
  rintro ⟨l,r⟩
  obtain rfl := (B.marked l).1
  exact congrArg _ (inj _ (Prod.ext (B.marked l).2 (B.marked r).2))

def union : Graph g where
  ab := B.ends fun i => (B.graph i).ab
  bc := B.ends fun i => (B.graph i).bc
  ac := B.ends fun i => (B.graph i).ac
  ab_inj := B.ends_inj fun i => (B.graph i).ab_inj
  bc_inj := B.ends_inj fun i => (B.graph i).bc_inj
  ac_inj := B.ends_inj fun i => (B.graph i).ac_inj

end Bundle

end CubicHP.Threshold
