module

public import SquareFold.Pruning

/-! Combine different numerical checkers within one color partition.
All branches are still obligations. A rare color order can be
discharged by a separate proof of its entire spacing problem. -/
@[expose] public section
namespace SquareFold.Circle.Orbit
open Partial
variable {n k r m : ℕ} {l : List ℕ}

def Region (n m k r : ℕ) (l : List ℕ) : Prop :=
  ∀ (c : Fin n → Bool) (g : Fin n → ℕ), valid m 0 c g → Least c →
    Incomplete c k r l → Wins m g

def Row (n m : ℕ) (l : List ℕ) : Prop :=
  ∀ g : Fin n → ℕ, valid m 0 (lowerBits n l) g → Wins m g

namespace Region

theorem join (a : Region n m k (r+1) l) (b : Region n m k r (k::l)) :
    Region n m (k+1) (r+1) l := by
  intro c g v canon p
  rcases p.split with z|o
  · exact a _ _ v canon z
  exact b _ _ v canon o

theorem regular (big : 7 ≤ m) (ok : Checked n m k r l) : Region n m k r l := by
  intro c g v canon p
  obtain ⟨b,h⟩ := ok
  exact Forest.checked v big canon p h

theorem exactRow (done : Row n m l) : Region n m k 0 l := by
  intro c g v _ p
  have e : remaining c k = ∅ := Finset.card_eq_zero.mp p.rem
  have eq : lowerBits n l = c := by
    funext i
    have h : c i = true → k ≤ i.val := by
      intro ci
      by_contra small
      have hi : i ∈ remaining c k := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,lt_of_not_ge small,ci⟩
      rw [e] at hi
      exact Finset.notMem_empty i hi
    simp [lowerBits,p.acc,and_iff_right_of_imp h]
  rw [← eq] at v
  exact done _ v

theorem sufficient (big : 7 ≤ m) (all : Region (2*m) m (2*m) m []) : Search.Covered m := by
  intro j ok n c g v _
  have ej := ok.2.2.2 big
  subst j
  have eq : n = 2*m := v.1
  subst n
  rw [need,ite_eq_right (by omega)]
  apply least _ v
  intro c g valid' canonical
  apply all c g valid' canonical
  refine ⟨le_rfl,?_,?_⟩
  · simpa only [remaining,Fin.isLt,true_and] using valid'.2.1
  · intro i
    simp [not_le_of_gt i.isLt]

end Region
end SquareFold.Circle.Orbit
