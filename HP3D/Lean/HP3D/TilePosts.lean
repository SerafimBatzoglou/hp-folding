module

public import HP3D.TileFill

/-! Walk either way along a column. For a two-column tile the lower levels can coincide or the second can be one lower. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

def post (x z y : ℤ) (n : ℕ) : Set Cell := {p |
  p 0=x ∧ p 2=z ∧ y ≤ p 1 ∧ p 1 < y+n}

theorem Filled.reverse {s : Set Cell} {x y : Cell} {n : ℕ} (g : Filled s x y n) :
    Filled s y x n := by
  obtain ⟨e,B,h,f⟩ := g
  have t := h.reverse
  rw [solid,List.reverse_replicate] at t
  exact ⟨e,B,t,f⟩

theorem up (x z y : ℤ) {n : ℕ} (e : 0 < n) :
    Filled (post x z y n) (pt x y z) (pt x (y+n-1) z) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : n=0
    · subst n
      rw [show post x z y (0+1) = {pt x y z} by
        ext p
        constructor
        · rintro ⟨x',z',l,r⟩
          exact extCell x' (by simp; omega) z'
        rintro rfl
        simp [post]]
      simpa using point (pt x y z)
    have t := (ih (by omega)).concat (point (pt x (y+n) z))
      (by simp [step_delta]; decide) (by simp [post])
    rw [show post x z y (n+1) = post x z y n ∪ {pt x (y+n) z} by
      ext p
      constructor
      · rintro ⟨x',z',l,r⟩
        by_cases f : p 1 < y+n
        · exact .inl ⟨x',z',l,f⟩
        exact .inr (extCell x' (by simp; omega) z')
      rintro (⟨x',z',l,r⟩|rfl)
      · exact ⟨x',z',l,by omega⟩
      simp [post]]
    rw [show y+((n+1:ℕ):ℤ)-1 = y+n by omega]
    exact t

theorem apart {x x' z y y' : ℤ} {m n : ℕ} (h : x ≠ x') :
    Disjoint (post x z y m) (post x' z y' n) :=
  Set.disjoint_left.mpr fun _ a b => h (a.1.symm.trans b.1)

theorem pair (x z y y' : ℤ) {m n : ℕ} (a : 0 < m) (b : 0 < n)
    (d : y'=y ∨ y'=y-1) :
    Filled (post x z y m ∪ post (x+1) z y' n) (pt x (y+m-1) z)
      (pt (x+1) (y'+n-1) z) (m+n) := by
  apply (up x z y a).reverse.concat (up (x+1) z y' b) _ (apart (by omega))
  rcases d with rfl|rfl <;> simp [step_delta] <;> decide

end Tiles

end HP3D.Profile.Runs
