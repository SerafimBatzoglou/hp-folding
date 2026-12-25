module

public import FccHP.FullLayout

/-! A common table of word-index tests fixed before any fold is given. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {D : Family bits p g} {i j : Inner g p} {l r : Side g p}
  {z : Fin bits} {t : Test}
  {borrow : Inner g p → Tests w bits} {give : Side g p → Tests w bits}

namespace Family

def innerRow (D : Family bits p g) (pos : 0 < bits) (w : Word) :=
  D.middle.rows pos w (D.split pos) (gap bits p g)

def sideRow (D : Family bits p g) (pos : 0 < bits) (w : Word) :=
  D.sides.rows pos w 0 (gap bits p g)

theorem Layout.separate (h : D.Layout pos w) (i : Inner g p) (l : Side g p) :
    Fold.Apart (108*bits) (D.innerRow pos w i) (D.sideRow pos w l) := by
  intro s _ x u v
  exact (Nat.not_lt_of_le (h.middle.interval u).1) (h.sides.interval v).2

theorem Layout.locate (h : D.Layout pos w) (m : Center x)
    (arm : HasArm (seven bits pos) x (calendar bits pos s)) :
    (∃ l, D.sideRow pos w l s x) ∨ ∃ i, D.innerRow pos w i s x := by
  by_cases b : x.val < D.split pos
  · obtain ⟨l,lo,hi⟩ := h.sides.cover x (Nat.zero_le _) b m
    exact .inl ⟨l,lo,hi,m,arm⟩
  have e : x.val < D.stop pos := Nat.lt_of_not_ge (fun ge => h.idle x ge m s arm)
  obtain ⟨i,lo,hi⟩ := h.middle.cover x (Nat.le_of_not_lt b) e m
  exact .inr ⟨i,lo,hi,m,arm⟩

end Family

def EdgeGroup.ReadAll (A : EdgeGroup bits g p) (pos : 0 < bits) (w : Word) (o d : ℕ)
    (table : Fin g × Fin p → Tests w bits) :=
  ∀ u, Record pos w (A u.1 u.2) (A.address pos o d u)
    (A.address pos o d u + (A.piece pos u).length) (table u)

theorem Placed.read {A : EdgeGroup bits g p} (h : Placed pos w o e d A) :
    ∃ table, A.ReadAll pos w o d table := by
  have t := fun u : Fin g × Fin p => read_packet (pos := pos)
    (A u.1 u.2) (h.enclosed u)
  exact ⟨fun u => Classical.choose (t u),fun u => Classical.choose_spec (t u)⟩

namespace Family

structure Book (D : Family bits p g) (pos : 0 < bits) (w : Word)
    (borrow : Inner g p → Tests w bits) (give : Side g p → Tests w bits) : Prop
    extends D.Layout pos w where
  outerRead : D.sides.ReadAll pos w 0 (gap bits p g) give
  innerRead : D.middle.ReadAll pos w (D.split pos) (gap bits p g) borrow

theorem Layout.book (h : D.Layout pos w) : ∃ bor giv, D.Book pos w bor giv := by
  obtain ⟨giv,hg⟩ := h.sides.read
  obtain ⟨bor,hb⟩ := h.middle.read
  exact ⟨bor,giv,h,hg,hb⟩

end Family
end FccHP.Seven
