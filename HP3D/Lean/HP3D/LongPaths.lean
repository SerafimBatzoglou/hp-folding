module

public import HP3D.LongBounds

/-! Full physical long returns on the two source columns, with arbitrary terminal depths and all donor and tube credits. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

namespace Style

theorem award_crop (c : Style) (extra : Bool) (k l t : ℕ) :
    award extra k c ≤ l+award extra (k-l-t) c+t := by
  cases c <;> simp only [award] <;> omega

theorem full (c : Style) {p q : ℤ} (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2)
    {w : Gaps} {k : ℕ} (d : 7 ≤ k) {r : ℕ → ℕ} (h : Reps w k r) (extra : Bool) :
    Prize (Mark r k) (c.bank extra) (c.rangeOf p q) (pt 0 p 0) (pt 1 q 0)
      (Lower.span w) (30+10*k) (award extra k c) := by
  obtain ⟨l,t,u,j,e,s,v,g⟩ := crop h d (c.short a.1) (c.short b.1)
  have space := g.space (by omega)
  have path := wrap (c.ascend (x:=0) (.inl rfl) a j extra)
    (c.middle g (by omega) extra)
    (c.ascend (x:=1) (.inr rfl) b e extra) (n:=Lower.span w)
    (by omega) (by omega) (fun _ => c.only_dock) (by
      rintro m (i|i) o
      · have := i.1
        have := o.1
        omega
      exact c.only_dock o i)
  exact path.mono (c.confined a.2 b.2) (by omega) (c.award_crop ..) (fun _ _ => id)

theorem payment (c : Style) {p q : ℤ} (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2)
    {w : Gaps} {k : ℕ} (e : k+1 ≤ positives w) (d : 7 ≤ k) (extra : Bool) :
    ∃ r, Reps w k r ∧ Prize (Mark r k) (c.bank extra) (c.rangeOf p q)
      (pt 0 p 0) (pt 1 q 0) (Lower.span w) (30+10*k) (award extra k c) := by
  obtain ⟨r,h⟩ := reps w k e
  exact ⟨r,h,c.full a b d h extra⟩

end Style

end Long

end HP3D.Profile.Runs.Returns
