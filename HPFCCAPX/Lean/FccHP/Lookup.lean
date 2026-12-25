module

public import FccHP.FindSide

/-! A deterministic test for a single partner. The inputs are the
endpoint bit data, a positive bit length and the returned coordinates. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {D : Family bits p g} {i j : Inner g p} {l r : Side g p}
  {z : Fin bits} {t : Test}
  {borrow : Inner g p → Tests w bits} {give : Side g p → Tests w bits}
variable {f : Fold w}
namespace Family

def lookup (D : Family bits p g) (pos : 0 < bits) (points : ℕ → Site)
    (i : Inner g p) (z : Fin bits) (t : Test) : Option (Side g p) :=
  let start := D.middle.startAt pos (D.centerStart pos) (gap bits p g) i
  let xs := packet pos (D.centerRole i.1 i.2)
  let s := cut z t
  let site := Fold.predict points (seven bits pos) (calendar bits pos s)
    (calendar bits pos (s+1)).flip start xs
  site.bind (D.sides.find pos 0 (gap bits p g) (calendar bits pos s) points)

namespace Book
variable (h : D.Book pos w borrow give)
include h

theorem lookup_paid (need : ask ((D.pair i).1 z) ((D.pair i).2 z) t)
    (offer : (D.labels l).offers z t)
    (paid : f.Pays (seven bits pos) (calendar bits pos) (borrow i) (give l) z t) :
    D.lookup pos f.coord i z t = some l := by
  have read := (h.innerRead i).tests z t
  obtain ⟨low,high,ab,bc⟩ := read.order ((ac_asks _ _ _).mpr need)
  have turn := (h.request i z t need).2.2.2
  have probe := Fold.Exchange.fromOpening paid
  have g := probe.predict turn.2.1 turn.1 (h.middle.enclosed i) low
  obtain ⟨site,eq,tip⟩ := g (by rw [PortRow.flip]; exact high) ab bc
  have side := ((h.outerRead l).tests z t).first (((D.labels l).gives z t).mpr offer)
  have found := h.sides.find_tip side tip
  unfold lookup
  simp only [EdgeGroup.startAt_eq,centerStart_eq]
  erw [eq]
  exact found

end Book
end Family
end FccHP.Seven
