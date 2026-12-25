module

public import FccHP.Book

/-! Global equal-tag reversals at cut one can only have come from
a donor. No proximity, cleanliness or orientation hypotheses. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {D : Family bits p g} {i j : Inner g p} {l r : Side g p}
  {z : Fin bits} {t : Test}
  {borrow : Inner g p → Tests w bits} {give : Side g p → Tests w bits}

namespace Family.Book
variable (h : D.Book pos w borrow give)
include h

theorem request (i : Inner g p) (z : Fin bits) (t : Test)
    (need : ask ((D.pair i).1 z) ((D.pair i).2 z) t) :
    let u := borrow i z t
    let s := cut z t
    D.innerRow pos w i s u.other ∧ D.innerRow pos w i (s+1) u.one ∧
      D.innerRow pos w i (s+1) u.two ∧
      (seven bits pos).Opening (calendar bits pos) (108*bits) s u.other u.one u.two u.three :=
  ((h.innerRead i).tests z t).need ((ac_asks _ _ _).mpr need)

theorem donor (z : Fin bits) (t : Test) (mid : Center x) (rev : Reversal pos (cut z t) x y) :
    ∃ l : Side g p, (D.labels l).offers z t ∧
      let u := give l z t
      D.sideRow pos w l (cut z t) u.one ∧ D.sideRow pos w l (cut z t) u.three ∧
        (seven bits pos).Closing (calendar bits pos) (cut z t) u.one u.two u.three u.other ∧
        ((x = u.one ∧ y = u.two) ∨ (x = u.two ∧ y = u.one)) := by
  have arm : HasArm (seven bits pos) x (calendar bits pos (cut z t)) := by
    obtain ⟨a,_,leg,_⟩ := rev.2
    exact ⟨a,leg⟩
  rcases h.locate mid arm with ⟨l,m⟩|⟨i,m⟩
  · obtain ⟨offered,rest⟩ := ((h.outerRead l).tests z t).gives x y m rev
    exact ⟨l,((D.labels l).gives z t).mp offered,rest⟩
  · have bad : acRole ((D.pair i).1 z) ((D.pair i).2 z) t = .donor :=
      (((h.innerRead i).tests z t).gives x y m rev).1
    cases t <;> simp [acRole] at bad <;> split at bad <;> contradiction

end Family.Book
end FccHP.Seven
