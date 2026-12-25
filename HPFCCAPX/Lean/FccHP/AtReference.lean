module

public import FccHP.FullSchedule
public import Mathlib.Data.Fintype.Prod

/-! Packet comparisons at first middles, now without any externally
provided schedules or row witnesses. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {D : Family bits p g} {i j : Inner g p} {l r : Side g p}
  {z : Fin bits} {t : Test}
  {borrow : Inner g p → Tests w bits} {give : Side g p → Tests w bits}

namespace Family

def Paid (D : Family bits p g) (pos : 0 < bits) (f : Fold w)
    (borrow : Inner g p → Tests w bits) (give : Side g p → Tests w bits)
    (i : Inner g p) (l r : Side g p) :=
  Comparison (D.pair i).1 (D.pair i).2 D.labels
    (fun z t u => f.Pays (seven bits pos) (calendar bits pos) (borrow i) (give u) z t) l r

def Layout.Close (h : D.Layout pos w) (f : Fold w) (i : Inner g p) (l r : Side g p) :=
  f.pos (h.sides.ref l) ∈ box (radius bits) (f.pos (h.middle.ref i)) ∧
  f.pos (h.sides.ref r) ∈ box (radius bits) (f.pos (h.middle.ref i))

theorem Layout.Close.between {h : D.Layout pos w} {f : Fold w} (n : h.Close f i l r) :
    f.pos (h.sides.ref r) ∈ box (2*radius bits) (f.pos (h.sides.ref l)) := by
  rw [two_mul]
  exact box_add (box_symm n.1) n.2

namespace Book
variable (h : D.Book pos w borrow give) (f : Fold w)
include h

theorem at_reference (good : f.Compares bits pos (h.middle.ref i)) :
    ∃ l r, D.Paid pos f borrow give i l r ∧ h.Close f i l r := by
  obtain ⟨_,leg⟩ := (h.middle.at_ref i).2.2.2
  obtain ⟨l,r,cmp,near⟩ := good _ leg (h.schedule f i)
  exact ⟨l,r,cmp,near l (.inl rfl) _ (h.sides.at_ref l),near r (.inr rfl) _ (h.sides.at_ref r)⟩

theorem disjoint {l' r' : Side g p} (ne : i ≠ j)
    (a : D.Paid pos f borrow give i l r) (b : D.Paid pos f borrow give j l' r') :
    l ≠ l' ∧ l ≠ r' ∧ r ≠ l' ∧ r ≠ r' :=
  (h.schedule f i).no_reuse (h.schedule f j) (h.middle.apart ne) pos a b

end Book

theorem Layout.pullback (h : D.Layout pos w) (G : Finset (Idx w)) :
    ∃ B : Finset (Inner g p), B.card ≤ G.card ∧
      ∀ i, i ∉ B → h.middle.ref i ∉ G := by
  let B : Finset (Inner g p) := Finset.univ.filter (fun i => h.middle.ref i ∈ G)
  refine ⟨B,?_,fun i n m => n (Finset.mem_filter.mpr ⟨Finset.mem_univ i,m⟩)⟩
  exact Finset.card_le_card_of_injOn h.middle.ref
    (fun _ m => (Finset.mem_filter.mp m).2) h.middle.injective.injOn

end Family
end FccHP.Seven
