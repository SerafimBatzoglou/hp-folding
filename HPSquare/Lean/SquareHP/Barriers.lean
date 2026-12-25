module

public import SquareHP.ReadHome

/-! Terminal and divider obstructions, using the height of the
    whole frame also at a smaller divider. -/
@[expose] public section
namespace SquareHP.Strip
namespace Section
variable {s t f : Section} {Z e a : ℤ}

theorem Gap.cost (g : s.Gap t e) (c : s.Inside Z e) (h : f.Frame Z e) (y : t.y = f.y) :
    t.radius + 2*s.radius ≤ 56*Z+3*e := by
  unfold Gap at g
  unfold Inside at c
  unfold Frame at h
  omega

theorem Hit.cross (h : s.Hit t a) :
    ∃ x, s.lo ≤ x ∧ x < s.hi ∧ t.lo+a ≤ x ∧ x < t.hi-a := by
  obtain ⟨x,u,v⟩ := Finset.not_disjoint_iff.mp h
  exact ⟨x,(Finset.mem_Ico.mp u).1,(Finset.mem_Ico.mp u).2,Finset.mem_Ico.mp v⟩

theorem Hit.inside_terminals {l r : Section} (h : s.Hit f a)
    (first : l.lo = f.lo) (last : r.hi = f.hi)
    (wide : a ≤ s.hi-s.lo) (left : a ≤ l.hi-l.lo) (right : a ≤ r.hi-r.lo)
    (u : ¬s.Overlap l a) (v : ¬s.Overlap r a) :
    l.hi-a < s.lo ∧ s.hi < r.lo+a := by
  obtain ⟨x,b,c,d,g⟩ := h.cross
  unfold Overlap at u v
  omega

theorem avoid_divider (u : ¬s.Overlap t a) (long : a ≤ s.hi-s.lo) (wide : a ≤ t.hi-t.lo) :
    s.hi < t.lo+a ∨ t.hi-a < s.lo := by
  unfold Overlap at u
  omega

end Section

namespace Packing
variable {ι : Type} {I D : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
  {p : ι → ℕ → Site} {v : ι → Site} {Q Z e a : ℤ}
  (G : Packing I D n r p v Q Z e)
  {i k : ι} {s t f : Section}
  (m : i ∈ I) (h : i ∉ D) (u : k ∈ I) (w : k ∉ D) (ne : i ≠ k)
  (c : s.Covered (n i) (r i) (p i)) (d : t.Covered (n k) (r k) (p k))
  (pos : 0 ≤ e) (small : 7*e < 2*Z) (large : 120*e < a)
  (frame : f.Frame Z e) (y : t.y = f.y)
include G m h u w ne c d pos small large frame y

theorem barrier (size : (17*Z ≤ 2*s.radius ∧ 44*Z ≤ t.radius) ∨
    (11*Z ≤ s.radius ∧ 38*Z ≤ t.radius)) : ¬s.Overlap t a := by
  intro o
  have g := G.overlap m h u w ne c d pos large o
  have b : s.lo < s.hi := by unfold Section.Overlap at o; omega
  have := g.cost (G.inside m h c b) frame y
  omega

end Packing
end SquareHP.Strip
