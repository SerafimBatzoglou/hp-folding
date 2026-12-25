module
public import TriAPX.LocalDamage

/-! Per-level incidence accounting. The geometric obligation is
that a failed clause must have an incident bad disk or anchor. -/
@[expose] public section
namespace TriAPX
open Finset

structure Incidence {w : Word} {p : ℕ} (L : Level w p) (W V : Wall w) (n d : ℕ) where
  unit : Fin L.n → Finset (Fin n)
  right : ℕ → Finset (Fin n)
  left : ℕ → Finset (Fin n)
  disk : ∀ i, (unit i).card ≤ d
  x : ∀ i < W.n, (right i).card ≤ 2*d
  y : ∀ i < V.n, (left i).card ≤ 2*d

namespace Incidence
variable {w : Word} {f : Fold w} {W V : Wall w} {s p n d k : ℕ}
  {L : Level w p} (I : Incidence L W V n d)

def affected (f : Fold w) := (L.bad f).biUnion I.unit ∪
  ((W.bad f).biUnion I.right ∪ (V.bad f).biUnion I.left)

theorem count (f : Fold w) : (I.affected f).card ≤
    ((L.bad f).card + 2*((W.bad f).card + (V.bad f).card))*d := by
  have u := card_biUnion_le_card_mul (L.bad f) I.unit d (fun i _ => I.disk i)
  have x := card_biUnion_le_card_mul (W.bad f) I.right (2*d)
    (fun i m => I.x i (mem_range.mp (mem_filter.mp m).1))
  have y := card_biUnion_le_card_mul (V.bad f) I.left (2*d)
    (fun i m => I.y i (mem_range.mp (mem_filter.mp m).1))
  apply (card_union_le ..).trans
  apply (Nat.add_le_add u ((card_union_le ..).trans (Nat.add_le_add x y))).trans
  exact le_of_eq (by ring)

theorem budget (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (density : L.n ≤ 242*n)
    (damage : 3*((W.bad f).card + (V.bad f).card) ≤ 44*deficit f) :
    (I.affected f).card*p ≤ (41*deficit f*p + 968*n)*d := by
  have a := L.clause_budget cap odd tail density f
  have b := Nat.mul_le_mul_right p (show 2*((W.bad f).card + (V.bad f).card) ≤
    30*deficit f by omega)
  have c := Nat.mul_le_mul_right p (I.count f)
  rw [Nat.mul_right_comm _ d p,Nat.add_mul] at c
  rw [show 41*deficit f*p = 11*deficit f*p+30*deficit f*p by ring]
  exact c.trans (Nat.mul_le_mul_right d (by omega))

/-- Stronger constants than (A), conditional on geometric coverage
of the failed clauses in the small-deficit case. -/
theorem transfer {E R : ℤ} (U : Roof w k) (cap : Isolated w) (odd : OddBlocks w)
    (tail : Tailed w s) (sz : U.Sized E R)
    (positive : 1 ≤ d) (density : L.n ≤ 242*n)
    (front : W.front = true) (rear : V.front = false)
    (guards : 200*n ≤ k) (failed : Finset (Fin n))
    (charge : deficit f < 2*n → ∀ D, U.recover cap odd tail f = some D →
      U.Recovered D E R → W.Fits D E R ∧ V.Fits D E R ∧ failed ⊆ I.affected f) :
    failed.card*p ≤ (41*deficit f*p + 968*n)*d := by
  by_cases h : deficit f < 2*n
  · obtain ⟨D,got,r⟩ := U.obtain_data (f := f) cap odd tail sz (by omega)
    obtain ⟨x,y,sub⟩ := charge h D got r
    exact (Nat.mul_le_mul_right p (card_le_card sub)).trans
      (I.budget cap odd tail density (U.anchors cap odd tail sz got front rear x y).1)
  have a : failed.card ≤ n := by simpa using card_le_univ failed
  have b := Nat.mul_le_mul_right p (show failed.card ≤ 41*deficit f by omega)
  exact b.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ positive))

end Incidence
end TriAPX
