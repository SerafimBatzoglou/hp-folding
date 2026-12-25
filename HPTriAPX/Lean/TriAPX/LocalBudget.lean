module
public import TriAPX.LevelSlice

/-! The additive term uses the number of clauses of this level.
The same decoded assignment works for every choice of level. -/
@[expose] public section
namespace TriAPX.Plan.Layout
open Finset
variable {w : Word} {v n p q d : ℕ} {P : Plan w} {X : Variables w v} {F : Formula v n}
  (A : P.Layout X F p d)

theorem localized (B : A.level.Slice q) (S : Finset (Fin n))
    (cover : A.incidence.Covers B S) (density : B.localList.n ≤ 242*S.card) (f : Fold w) :
    (failures F (P.decode X f) ∩ S).card*q ≤
      (41*deficit f*q+968*S.card)*d := by
  have size := A.size
  have guards := P.guards
  by_cases h : deficit f < 2*n
  · obtain ⟨D,got,r⟩ := P.U.obtain_data (f := f) P.cap P.odd P.tail P.sz (by omega)
    have x := P.front.fits r
    have y := P.rear.fits r
    have scene := P.scene got (by omega)
    have bad : failures F (P.decode X f) ∩ S ⊆ (A.incidence.restrict B).affected f := by
      intro i m
      obtain ⟨u,l⟩ := mem_inter.mp m
      apply A.incidence.hits B cover l
      by_contra g
      obtain ⟨row⟩ := (A.clause i).realize scene (A.incidence.met g) (A.uses i)
      apply (mem_filter.mp u).2
      simpa only [decode,Roof.assignment,got] using row.satisfied
    exact (Nat.mul_le_mul_right q (card_le_card bad)).trans
      ((A.incidence.restrict B).localBudget P.cap P.odd P.tail density
        (P.U.anchors P.cap P.odd P.tail P.sz got P.floor.front P.floor.rear x y).1)
  have a : (failures F (P.decode X f) ∩ S).card ≤ n := by
    simpa using card_le_univ (failures F (P.decode X f) ∩ S)
  have b := Nat.mul_le_mul_right q
    (show (failures F (P.decode X f) ∩ S).card ≤ 41*deficit f by omega)
  exact b.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ A.positive))

end TriAPX.Plan.Layout
