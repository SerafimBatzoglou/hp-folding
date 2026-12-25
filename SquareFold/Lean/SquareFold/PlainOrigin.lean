module

public import SquareFold.PlainCells

/-! An inserted site has only one possible neighboring selected
center. That center is skipped and cannot be plain in the other
reading. Record the actual site memberships for drawing. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units Match

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y : ℤ}
  {d : Disjoint A B} {h : units B < units A} {m : Offer}

theorem insertion_free (s : Sides A B) {a : Option (Ending ℤ)} {p : Ending ℤ}
    (c : Cell.plain x a ∈ (reading d h (!rev)).cells)
    (i : Cell.plain y (some p) ∈ (reading d h rev).cells)
    (f : p.run.flag) : bond x p.tip = 0 := by
  obtain ⟨t,u⟩ := prior_flag i f
  have z : -x ∈ X rev (centers A) := by
    have q := signed_flip (cell_center c)
    rw [Bool.not_not] at q
    exact q
  have v := signed_flip (Finset.mem_sdiff.mp t).1
  unfold bond
  split
  · rename_i e
    rcases e with e|e
    · have := s.spaced rev _ z _ u (by omega)
      omega
    exact (plain_empty s c (by rwa [show x+1 = -p.tip by omega])).elim
  rfl

structure Origin (A B : Finset (Idx w)) (m : Offer) : Prop where
  centerSite : m.center ∈ X (!m.centerLeft) (centers A)
  tipSite : m.tip ∈ tips (X m.centerLeft B)
  rule : if m.insertion then m.singleton = true ∧ bond m.center m.tip = 0
         else m.singleton = single (X m.centerLeft B) m.tip

theorem Origin.partner (o : Origin A B m) : m.tip ∈ X m.centerLeft B :=
  (Finset.mem_sdiff.mp o.tipSite).1

theorem Origin.head (o : Origin A B m) : front m ∈ X m.centerLeft B := by
  have e := o.rule
  by_cases a : m.singleton = true
  · simpa only [front,width,a,↓reduceIte,sub_zero] using o.partner
  have q : m.singleton = single (X m.centerLeft B) m.tip := by
    split at e
    · exact (a e.1).elim
    exact e
  have g : m.tip-2 ∈ pairs (X m.centerLeft B) := by
    by_contra i
    exact a (q.trans (decide_eq_true i))
  rw [front,width,ite_eq_right a]
  exact start g

theorem Origin.account (o : Origin A B m) :
    edgesUsed m = incidence m.center m.tip m.singleton := by
  have e := o.rule
  rw [edgesUsed]
  split
  · rename_i h
    rw [ite_eq_left h] at e
    simp [incidence,e.1,e.2]
  rfl

theorem Origin.shape (s : Sides A B) (o : Origin A B m) (p : m.charge ≤ startPrice m) :
    Shape (Sites.period w) m := by
  have e : m.tip ∈ X (!(!m.centerLeft)) B := by rw [Bool.not_not]; exact o.partner
  obtain ⟨a,b,c⟩ := s.distance o.centerSite e
  exact ⟨a,b,c,by unfold startPrice at p; split at p <;> omega,o.account⟩

theorem origin_insert (s : Sides A B) {a : Option (Ending ℤ)} {p : Ending ℤ}
    (c : Cell.plain x a ∈ (reading d h (!rev)).cells)
    (i : Cell.plain y (some p) ∈ (reading d h rev).cells)
    (f : p.run.flag) (z : ℤ) : Origin A B ⟨rev,x,p.tip,true,true,z⟩ :=
  ⟨cell_center c,(prior_flag i f).1,⟨rfl,insertion_free s c i f⟩⟩

end SquareFold.Alignment
