module

public import SquareFold.ArcTriangle
public import SquareFold.ArcSites
public import SquareFold.ThinFold

/-! Keep the actual midpoint rank of a split between two free bins. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
open Sites (Board)
variable {H : ℕ} {w : Word} {b : Board w} {i : Bool} {T A B C D U V : Finset ℤ}
  {u v : ℤ}

theorem Limited.single (z : Limited b H) (h : Four b i T A B C D) :
    min A.card (B.card+D.card) ≤ H := by
  have group : Group b T (!i) (B ∪ D) := by
    refine ⟨Finset.union_subset h.u.1 h.d.1,fun x p => ?_⟩
    exact (Finset.mem_union.mp p).elim (h.u.2 x) (h.d.2 x)
  have sep : Before A (B ∪ D) :=
    fun x p y q => (Finset.mem_union.mp q).elim (h.ab x p y) (h.ad x p y)
  have f : Four b i T A ∅ ∅ (B ∪ D) := by
    refine ⟨h.tight,h.a,h.u.restrict (Finset.empty_subset _),
      h.c.restrict (Finset.empty_subset _),group,?_,?_,sep,?_,?_,?_⟩ <;> simp [Before]
  simpa only [Finset.card_union_of_disjoint h.bd.disjoint,Finset.card_empty,min_self,add_zero]
    using z f

theorem Limited.six (z : Limited b H) (h : Four b i T A B C D) :
    TestPair H B.card D.card A.card C.card := by
  have a := z.single h
  have c := z.single h.rotate.rotate
  have d := z.single h.rotate.rotate.rotate
  have e := z.single h.rotate
  simp only [shift_card] at c d e
  obtain ⟨p,q⟩ := z.both h
  constructor <;> omega

theorem rank_front (b : Board w) (uv : u < v) (space : ∀ x ∈ V, v < x+b.n) :
    count V u + (front (turn b V u) v).card = count V v := by
  have eq : front (turn b V u) v = span V u v := by
    ext x
    simp only [turn,front,span,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨y,i,rfl⟩,small⟩
      have := space y i
      unfold roll at *
      split_ifs at * <;> first | omega | exact ⟨i,by omega,by omega⟩
    rintro ⟨i,j,k⟩
    exact ⟨⟨x,i,by simp [roll,j.not_gt]⟩,k⟩
  rw [eq]
  exact span_count V uv.le

theorem Limited.split_test (z : Limited b H) (t : Tight b.n T) (a : Group b T false V)
    (c : Group b T true U) (uv : u < v) (space : ∀ x ∈ V, v < x+b.n)
    (f : Before (front (turn b V u) v) (front (turn b U u) v))
    (g : Before (back (turn b V u) v) (back (turn b U u) v)) :
    let gap := count V v - count V u
    TestPair H (front (turn b U u) v).card (back (turn b U u) v).card gap (V.card-gap) := by
  let X := turn b U u
  let Y := turn b V u
  have h : Four b false (turn b T u) (front Y v) (front X v) (back Y v) (back X v) :=
    ⟨t.rolled u b.even,(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),f,split_at _ _ _,split_at _ _ _,
     split_at _ _ _,split_at _ _ _,g⟩
  have e := split_card Y v
  have eq : Y.card = V.card := t.roll_card b.pos a.1 u
  have r : count V u + (front Y v).card = count V v := rank_front b uv space
  intro gap
  rw [show gap = (front Y v).card by unfold gap; omega,
    show V.card - (front Y v).card = (back Y v).card by omega]
  exact z.six h

end SquareFold.Swing.Arcs
