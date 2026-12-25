module

public import SquareHP.PieceSpan

/-! Derive the small-piece dimensions from the thirty- and five-square
    words of radii, including the actual first end of each token. -/
@[expose] public section
namespace SquareHP.Strip

def coverSpan (Z : ℤ) (p : ℕ → Site) (v : Site) :=
  segment (coverRad Z) p v 0 29 (17*Z/2)

def tokenSpan (Z L t : ℤ) (p : ℕ → Site) (v : Site) :=
  segment (tokenRad Z L t) p v 0 4 (11*Z)

def tokenTip (Z L t : ℤ) (p : ℕ → Site) (v : Site) :=
  segment (tokenRad Z L t) p v 0 0 (13*Z-t/2-L)

structure Minor (n : ℕ) (r : ℕ → ℤ) (p : ℕ → Site) (s : Section) (Q Z e : ℤ) : Prop where
  wide : 119*Z+60*e ≤ s.hi-s.lo
  within : -e ≤ s.lo ∧ s.hi ≤ Q+e
  size : 17*Z ≤ 2*s.radius
  cover : s.Covered n r p

variable {Z L a e Q t : ℤ} {p : ℕ → Site} {v : Site}
  (S : Units Z L a e)
include S

theorem cover_span (G : Tangent 30 (coverRad Z) p v Q Z e) :
    Minor 30 (coverRad Z) p (coverSpan Z p v) Q Z e ∧
      (coverSpan Z p v).hi-(coverSpan Z p v).lo = 510*Z := by
  have := S.fine
  have := S.trim
  have := S.tolerance
  have := S.even
  have := S.error
  obtain ⟨_,B⟩ := G.whole (by decide) (by decide) (cover_width S) (by omega)
    (b := 17*Z/2) (fun _ => le_rfl)
  change Projection 30 _ _ (coverSpan Z p v) _ _ _ _ at B
  have := B.size
  have := B.length
  exact ⟨⟨by omega,B.within,by omega,B.used⟩,B.length⟩

theorem token_span (c : Label Z t) (G : Tangent 5 (tokenRad Z L t) p v Q Z e) :
    Minor 5 (tokenRad Z L t) p (tokenSpan Z L t p v) Q Z e ∧
      (tokenSpan Z L t p v).radius = 11*Z ∧
      (tokenSpan Z L t p v).hi-(tokenSpan Z L t p v).lo = 120*Z+4*t-4*L ∧
      Horizontal v := by
  have := S.fine
  have := S.trim
  have := S.tolerance
  have := S.error
  have := c.lower
  obtain ⟨u,B⟩ := G.whole (by decide) (by decide) (token_width c L) (by omega)
    (fun j => (token_bounds S c j).1)
  change Projection 5 _ _ (tokenSpan Z L t p v) _ _ _ _ at B
  have := B.size
  have := B.length
  exact ⟨⟨by omega,B.within,by omega,B.used⟩,B.size,B.length,u⟩

theorem token_tip (c : Label Z t) (G : Tangent 5 (tokenRad Z L t) p v Q Z e) :
    (tokenTip Z L t p v).Covered 5 (tokenRad Z L t) p ∧
    25*Z ≤ (tokenTip Z L t p v).hi-(tokenTip Z L t p v).lo ∧
    25*Z ≤ 2*(tokenTip Z L t p v).radius ∧
    (tokenTip Z L t p v).Within (tokenSpan Z L t p v) 0 ∧
    26*Z-t-2*L ≤ 2*(tokenTip Z L t p v).radius := by
  have u := (token_span S c G).2.2.2
  have := S.fine
  have := S.pos
  have := c.upper
  unfold tokenTip tokenSpan
  refine ⟨G.cover u (by decide) le_rfl (by decide) ?_,?_,?_,
    G.nested u le_rfl (by decide) (by decide) (by decide)
      (fun j => by have := (token_bounds S c j).1; omega) _ _,?_⟩
  · intro j _ h
    rw [show j = 0 by omega]
    exact le_rfl
  · rw [G.length u (by decide) (by decide),extent_succ,extent_zero]
    change 25*Z ≤ 0 + 2*(13*Z-t/2-L) - 0
    omega
  all_goals rw [segment_b]; omega

end SquareHP.Strip
