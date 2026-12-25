module

public import SquareHP.VisitBox

/-! Clearance, axial access and both boundary conditions are proved
    on the complete supports of the three parts of a visit. -/
@[expose] public section
namespace SquareHP.Draw.Visit
variable {g : Visit} {S : Regions} {n : Costs} {r : ℕ} {p : Site}

theorem Valid.in_clear (v : g.Valid) (f : g.firstFan n S) (i : r ≤ 4)
    (a : g.inbound S r p) :
    g.interior p ∧ g.X-g.d ≤ p.1 ∧ g.upper ≤ p.2 ∧ ¬g.body p ∧
    (p.1 = g.b → p = westPort g.b g.Y r) ∧
    (p.2 = g.upper → p = southPort g.X g.upper r) := by
  unfold Valid at v
  simp only [interior,body,upper,westPort,southPort,Prod.ext_iff]
  rcases a with (k|k)|k
  · unfold westSouth horiz vert at k
    omega
  · have := Fall.box f _ i _ k
    omega
  unfold fallLine vert upper at k
  omega

theorem Valid.mark_clear (v : g.Valid) (a : g.markBox p) :
    g.interior p ∧ g.a < p.1 ∧ p.1 < g.b ∧ ¬g.body p := by
  unfold Valid at v
  unfold markBox lower upper at a
  unfold interior body
  omega

theorem Valid.entry_clear (v : g.Valid) (f : g.secondFan n S) (i : r ≤ 4)
    (a : g.approach S r p) :
    g.interior p ∧ g.E ≤ p.1 ∧ p.1 < g.b ∧ p.2 ≤ g.lower ∧
    (g.body p → p.2 = g.h-((r:ℤ)-2)) ∧
    (p.2 = g.lower → p = southPort g.X g.lower r) := by
  unfold Valid at v
  simp only [interior,body,lower,upper,southPort,Prod.ext_iff]
  rcases a with (k|k)|k
  · unfold fallLine vert lower upper at k
    omega
  · have := Fall.box f _ i _ k
    omega
  unfold southWest horiz vert at k
  omega

theorem Valid.out_clear (v : g.Valid) (i : r ≤ 4) (a : g.outbound r p) :
    g.interior p ∧ p.1 ≤ g.W ∧ (g.body p → p.2 = g.h-((r:ℤ)-2)) ∧
      (p.1 = g.a → p = westPort g.a g.Y r) := by
  unfold Valid at v
  simp only [Visit.outbound,westRise,horiz,vert] at a
  simp only [interior,body,westPort,Prod.ext_iff]
  omega

end SquareHP.Draw.Visit
