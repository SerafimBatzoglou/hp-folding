module
public import TriAPX.SingleGap

/-! A separately labeled subsequence of the disk list can be
charged on its own, while sharing the original walls and decoder. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {p q n d s : ℕ} {L : Level w p} {W V : Wall w}

/-- Positions in the global list, with an independent proof of
reservation and periodicity on their local numbering. -/
structure Level.Slice (L : Level w p) (q : ℕ) where
  localList : Level w q
  slot : Fin localList.n → Fin L.n
  same : ∀ j, localList.item j = L.item (slot j)

namespace Incidence
variable (I : Incidence L W V n d) (B : L.Slice q)

def restrict : Incidence B.localList W V n d where
  unit j := I.unit (B.slot j)
  right := I.right
  left := I.left
  disk j := I.disk (B.slot j)
  x := I.x
  y := I.y

def Covers (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, i ∈ I.unit j → ∃ k, B.slot k = j

theorem hits {S : Finset (Fin n)} (h : I.Covers B S) {i : Fin n} (m : i ∈ S)
    {f : Fold w} (u : i ∈ I.affected f) : i ∈ (I.restrict B).affected f := by
  rw [affected,mem_union] at u ⊢
  rcases u with v|v
  · obtain ⟨j,b,a⟩ := mem_biUnion.mp v
    obtain ⟨k,rfl⟩ := h i m j a
    left
    refine mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,a⟩
    rw [B.same]
    exact (mem_filter.mp b).2
  exact Or.inr v

theorem localBudget {f : Fold w} (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    {m : ℕ} (density : L.n ≤ 242*m)
    (damage : 3*((W.bad f).card + (V.bad f).card) ≤ 44*deficit f) :
    (I.affected f).card*p ≤ (41*deficit f*p + 968*m)*d := by
  have a := L.clause_budget cap odd tail density f
  have b := Nat.mul_le_mul_right p (show 2*((W.bad f).card + (V.bad f).card) ≤
    30*deficit f by omega)
  have c := Nat.mul_le_mul_right p (I.count f)
  rw [Nat.mul_right_comm _ d p,Nat.add_mul] at c
  rw [show 41*deficit f*p = 11*deficit f*p+30*deficit f*p by ring]
  exact c.trans (Nat.mul_le_mul_right d (by omega))

end Incidence
end TriAPX
