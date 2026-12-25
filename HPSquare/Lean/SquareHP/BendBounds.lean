module

public import SquareHP.OuterJoin

/-! Uniform enclosures for both bends. The side facing the marks
    meets the joining line only at a port. Away from the adjustment
    column and on its outer side only the horizontal run is possible. -/
@[expose] public section
namespace SquareHP.Draw
variable {a b x y z t u h d : ℤ} {n : Costs} {S : Regions} {r : ℕ} {p : Site}

theorem Fall.arrival_bounds (g : Fall x t u d n S) (i : r ≤ 4) (w : x+d < b)
    (hi : t+4 < y) (gap : u < t) (lo : z < u) (radius : 2 ≤ d)
    (hit : arrival b x y t u z S r p) :
    (z < p.2 ∨ p = southPort x z r) ∧
    x-d ≤ p.1 ∧ p.1 ≤ b ∧ p.2 ≤ y+2 ∧ (x+d < p.1 → p.2 = y-((r:ℤ)-2)) := by
  rcases hit with (a|a)|a
  · simp only [westSouth,horiz,vert] at a
    exact ⟨.inl (by omega),by omega,by omega,by omega,by intro; omega⟩
  · have := g.box _ i _ a
    exact ⟨.inl (by omega),by omega,by omega,by omega,by intro; omega⟩
  simp only [fallLine,vert] at a
  simp only [southPort,Prod.ext_iff]
  omega

theorem Fall.entry_bounds (g : Fall x t u d n S) (i : r ≤ 4) (w : a < x-d)
    (hi : t < z) (gap : u < t) (lo : h+4 < u) (radius : 2 ≤ d)
    (hit : entry x a z t u h S r p) :
    (p.2 < z ∨ p = southPort x z r) ∧
    a ≤ p.1 ∧ p.1 ≤ x+d ∧ h-2 ≤ p.2 ∧ (p.1 < x-d → p.2 = h-((r:ℤ)-2)) := by
  rcases hit with (q|q)|q
  · simp only [fallLine,vert] at q
    simp only [southPort,Prod.ext_iff]
    omega
  · have := g.box _ i _ q
    exact ⟨.inl (by omega),by omega,by omega,by omega,by intro; omega⟩
  simp only [southWest,horiz,vert] at q
  exact ⟨.inl (by omega),by omega,by omega,by omega,by intro; omega⟩

def halfTurn (p : Site) : Site := (-p.1,-p.2)

theorem Spelled.half {c E l k} (v : Spelled c E l k (westPort (-b) (-y)) (westPort (-a) (-h)) S) :
    Spelled c E l k (eastPort b y) (eastPort a h) (imageRegions halfTurn S) := by
  have inj : Function.Injective halfTurn := by
    intro p q e
    simp only [halfTurn,Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  have step (p q : Site) (e : Adj p q) : Adj (halfTurn p) (halfTurn q) := by
    have := unit_cases e
    apply neighbor
    dsimp only [halfTurn]
    omega
  obtain ⟨ord,u,f,w,t⟩ := v
  refine ⟨ord,_,f.carry _ inj step,?_,fun k i j safe r a => step _ _ (t k i j safe r a)⟩
  intro r i
  simp only [imageTable,Function.comp_apply,(w r i).1,(w r i).2,westPort,eastPort,
    halfTurn,Prod.mk.injEq]
  omega

end SquareHP.Draw
