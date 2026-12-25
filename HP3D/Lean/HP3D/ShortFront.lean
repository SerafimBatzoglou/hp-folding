module

public import HP3D.ShortShelf

/-! Shallow-end payments and the isolated H with no room on either flank. Both are positive-side requests entirely on the source row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

variable {p q : ℤ} {w : Gaps}

def Shallow (w : Gaps) (p q : ℤ) :=
  ∃ i, Inside w i ∧ ((p = 0 ∧ i = 2) ∨ (q = 0 ∧ i+2 = Lower.span w))

theorem shallow (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2) (d : p-1 ≤ q ∧ q ≤ p+1)
    (h : Shallow w p q) (extra : Bool) : Earn w p q true extra (2+extra.toNat) := by
  obtain ⟨i,g,z⟩ := h
  have l := g.1
  have r := g.2.1
  have x := (short_counts extra).2.2.2.1
  have y := (short_counts extra).2.2.2.2.1
  by_cases short : Lower.span w = 4 ∧ p = 0 ∧ q = 0
  · have e := diagonal (p:=p) (q:=q) (w:=w) (i:=i) (y:=1)
      (by omega) (by omega) (by omega)
    exact e.first g x
  rcases z with ⟨hp,h⟩|⟨hq,h⟩
  · let j := (↑(Lower.span w) + q - 2 : ℤ).toNat
    have c := shelf (w:=w) (p:=p) (q:=q) (i:=i) (j:=j)
      (by omega) (by unfold j; omega) (by unfold j; omega) (by unfold j; omega)
    exact c.first g x
  let j := (2-p).toNat
  have c := shelf (w:=w) (p:=p) (q:=q) (i:=j) (j:=i)
    (by unfold j; omega) (by omega) (by unfold j; omega) (by omega)
  exact c.second g y

theorem tight {i : ℕ} (h : Inside w i) (a : (i:ℤ)+p = 3)
    (b : (Lower.span w:ℤ)-i+q = 3) (extra : Bool) : Earn w p q true extra 1 := by
  have r := h.2.1
  have c := diagonal (p:=p) (q:=q) (w:=w) (i:=i) (y:=2)
    (by omega) (by omega) (by omega)
  exact c.first h (short_counts extra).2.2.2.2.2

end Face

end HP3D.Profile.Runs.Returns
