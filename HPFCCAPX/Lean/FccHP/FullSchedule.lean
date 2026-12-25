module

public import FccHP.GlobalDonor

/-! Instantiate the geometric schedule at the actual first middle.
All central packets use the same table of donor indices. -/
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

theorem schedule (f : Fold w) (i : Inner g p) :
    f.Schedule (seven bits pos) (calendar bits pos) (h.middle.ref i)
      (D.pair i).1 (D.pair i).2 D.labels (D.innerRow pos w i)
      (D.sideRow pos w) (borrow i) give := by
  refine ⟨(h.innerRead i).strand,h.middle.at_ref i,fun l => (h.outerRead l).strand,
    h.separate i,fun _ _ ne => h.sides.apart ne,h.request i,?_⟩
  intro z t need X Y mx my edge _ _
  obtain ⟨l,offers,m1,m3,close,pair⟩ := h.donor z t mx ⟨my,edge⟩
  have through := (h.request i z t need).1
  have diff : (give l z t).three ≠ (borrow i z t).other := by
    intro eq
    rw [eq] at m3
    exact h.separate i l _ (Nat.lt_of_succ_lt (cut_inside z t)) _ through m3
  refine ⟨(give l z t).three,(give l z t).other,diff,?_⟩
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨close,l,offers,rfl,m1⟩
  · exact .inr ⟨close,l,offers,rfl,m1⟩

end Family.Book
end FccHP.Seven
